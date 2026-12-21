import Lean.Replay
import Lean.Util.CollectAxioms

/-! Replay the project declarations in a fresh environment with only library imports.
The command takes the empty-start build directory as its sole argument. -/

open Lean

private def localModule (n : Name) : Bool :=
  (`Levels).isPrefixOf n || n == `Conventions

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a build directory"
  initSearchPath (← findSysroot)
  let mut libs : Array Import := #[]
  let mut modules : NameSet := {}
  let mut required : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut repeats := 0
  let root := System.FilePath.mk dir
  let files ← (root / "Levels").readDir
  let mut entries : Array (Name × System.FilePath) := #[]
  for fn in (files.qsort fun a b => a.fileName < b.fileName) do
    unless fn.path.extension == some "olean" do continue
    let mod := ("Levels." ++ fn.fileName.dropRight 6).toName
    entries := entries.push (mod, fn.path)
  entries := entries.push (`Conventions, root / "Conventions.olean")
  for (mod, path) in entries do
    modules := modules.insert mod
    let (data, _) ← readModuleData path
    for dep in data.imports do
      if localModule dep.module then
        required := required.insert dep.module
      else if !libs.any (fun i => i.module == dep.module) then
        libs := libs.push dep
    for c in data.constants do
      match c with
      | .thmInfo _ => proofs := proofs+1
      | .defnInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throw <| IO.userError s!"unexpected declaration {c.name}"
      if let some prev := decls[c.name]? then
        let .thmInfo a := c | throw <| IO.userError s!"repeated non-theorem {c.name}"
        let .thmInfo b := prev | throw <| IO.userError s!"type conflict for {c.name}"
        unless a.type.equal b.type && a.levelParams == b.levelParams && a.value.equal b.value do
          throw <| IO.userError s!"inconsistent theorems {c.name}"
        repeats := repeats+1
        continue
      decls := decls.insert c.name c
  for m in required do
    unless modules.contains m do throw <| IO.userError s!"missing dependency {m}"
  let base ← importModules libs {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if localModule name then throw <| IO.userError s!"library contains {name}"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"name already present {name}"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    unless verified.contains name do throw <| IO.userError s!"missing declaration {name}"
  unless modules.toList.length == 163 do throw <| IO.userError "module count mismatch"
  for key in [`Levels.bitPair, `Levels.bitSame, `Levels.Alt.flip,
      `Levels.binaryModulePair, `Levels.Mat.xpos, `Levels.Mat.xlt,
      `Levels.Mat.Qpos, `Levels.Mat.Qlt, `Levels.Mat.x2,
      `Levels.Mat.xpow, `Levels.Mat.xpow_le, `Levels.Mat.xpow_lt,
      `Levels.Mat.Qpow, `Levels.Mat.Qpow_le, `Levels.Mat.Qpow_lt,
      `Levels.Mat.xpow_two, `Levels.Mat.qpos, `Levels.Mat.qle,
      `Levels.Mat.qzero, `Levels.Mat.qone, `Levels.Mat.tpos,
      `Levels.Mat.tlt, `Levels.Mat.qstep, `Levels.Mat.qnext,
      `Levels.Mat.tnext, `Levels.Mat.q_ratio, `Levels.Mat.qlt,
      `Levels.Mat.margin, `Levels.mem_mult, `Levels.residue_dvd,
      `Levels.residue_dvd_int, `Levels.order_one, `Levels.residue_one,
      `Levels.residue_order_pos, `Levels.layer_zero, `Levels.layer_anti,
      `Levels.unit_order, `Levels.value_span, `Levels.eval_annihilator,
      `Levels.unit_zero_iff, `Levels.Roots.zeroSum, `Levels.Roots.dim_aug,
      `Levels.Roots.oddMany, `Levels.Roots.proj_point, `Levels.Roots.atom_apply,
      `Levels.Roots.expand, `Levels.finite_character, `Levels.pay_yes,
      `Levels.pay_no, `Levels.pay_zero, `Levels.pay_nonneg,
      `Levels.pay_le, `Levels.Mass.summable, `Levels.Mass.nn_prob,
      `Levels.Mass.le_one, `Levels.Mass.congr, `Levels.Mass.mono,
      `Levels.Mass.split, `Levels.Mass.point, `Levels.Mass.all] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Levels.Mass.none, `Levels.Mat.gzero, `Levels.Mat.Dzero,
      `Levels.Mat.Azero, `Levels.Mat.gstep, `Levels.Mat.Dstep,
      `Levels.Mat.Astep, `Levels.Mat.Astart, `Levels.Mat.gpos,
      `Levels.Mat.Dpos, `Levels.Mat.ganti, `Levels.Mat.Danti,
      `Levels.Mat.gle, `Levels.Mat.Dle, `Levels.Mat.Apos,
      `Levels.Mat.Aanti, `Levels.Mat.glower_tail, `Levels.Mat.glower,
      `Levels.two_rows, `Levels.scale_top, `Levels.eta_pos,
      `Levels.eta_zero, `Levels.Window.ratio, `Levels.Window.error,
      `Levels.Mat.entry_pos, `Levels.Mat.diag, `Levels.Mat.origin_step,
      `Levels.Mat.entry_step, `Levels.Mat.frames_pos, `Levels.Mat.frames_factor,
      `Levels.Mat.frames_ratio, `Levels.Mat.Admissible.lt, `Levels.Mat.Admissible.shift,
      `Levels.Mat.Admissible.tilt, `Levels.Mat.tvalid, `Levels.Mat.le_D,
      `Levels.Mat.le_A, `Levels.Mat.glimit, `Levels.Mat.Dlimit,
      `Levels.Mat.Alimit, `Levels.Mat.gInf_lower, `Levels.Mat.gInf_pos,
      `Levels.Mat.dInf_pos, `Levels.Mat.aInf_pos, `Levels.Mat.aInf_le,
      `Levels.Mat.grow, `Levels.prod_sum, `Levels.Mass.rectangle,
      `Levels.Mass.left, `Levels.Mass.right, `Levels.Mass.sum_of_fibers,
      `Levels.Roots.move_apply, `Levels.Roots.move_project, `Levels.Roots.move_atom,
      `Levels.Roots.swap_expand, `Levels.Roots.weil_alt, `Levels.Roots.weil_atom,
      `Levels.Roots.weil_injective, `Levels.Roots.rank_weil, `Levels.Roots.atom_pair] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Levels.pay_ne, `Levels.Mass.push, `Levels.Mass.tail,
      `Levels.Mass.tail_all, `Levels.Mass.total_split, `Levels.Mass.sum_small,
      `Levels.Mass.cdf, `Levels.Mass.cdf_add, `Levels.Mat.gaussian_zero,
      `Levels.Mat.gaussian_self, `Levels.Mat.block_zero, `Levels.Mat.term_zero,
      `Levels.Mat.term_out, `Levels.Mat.gaussian_nn, `Levels.Mat.block_nn,
      `Levels.Mat.term_nn, `Levels.Mat.gaussian_step, `Levels.Mat.grass_product,
      `Levels.Mat.grass_ge, `Levels.Mat.ratio_bound, `Levels.Mat.grass_le,
      `Levels.Mat.q_add, `Levels.Roots.change_usage, `Levels.Roots.swap_rank,
      `Levels.Roots.swap_fix, `Levels.Mass.score_zero, `Levels.Mass.score_sum,
      `Levels.Mass.pgf_sum, `Levels.Mass.score_nn, `Levels.Mass.score_le,
      `Levels.Mass.score_step, `Levels.Mass.product_pgf, `Levels.Mass.embed,
      `Levels.Roots.same_row, `Levels.Roots.off_diagonal, `Levels.Roots.ext_atom,
      `Levels.Roots.invariant_zero, `Levels.Mat.block_succ, `Levels.Mat.block_shift,
      `Levels.Mat.term_step, `Levels.Mat.series_step, `Levels.Mat.partition_identity,
      `Levels.Mass.coeff_le, `Levels.Mass.coefficients, `Levels.Mass.pgf_law,
      `Levels.Roots.gap_zero, `Levels.Roots.no_invariants, `Levels.Roots.pair_in,
      `Levels.Roots.irreducible, `Levels.Transport.mul_nat, `Levels.Transport.fixed,
      `Levels.fixed_doubling, `Levels.Path.height_nil, `Levels.Path.height_cons,
      `Levels.Path.index_zero, `Levels.Path.index_nil, `Levels.Path.index_succ,
      `Levels.Path.size_nil, `Levels.Path.size_cons, `Levels.Path.size_append] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Levels.Path.length_le_size, `Levels.Path.index_pos, `Levels.Path.W_empty,
      `Levels.Path.W_head, `Levels.Path.gate_nn, `Levels.Path.Wnn,
      `Levels.Path.cond_nn, `Levels.Path.base_nn, `Levels.Path.base_nil,
      `Levels.Path.cond_nil, `Levels.Path.state_zero, `Levels.Path.state_out,
      `Levels.Path.state_nn, `Levels.Geometry.Exact.no_two, `Levels.Geometry.Exact.vanishing,
      `Levels.Path.sum_heads, `Levels.Roots.universal_zero, `Levels.Path.cond_cons,
      `Levels.Path.state_sum, `Levels.Path.normalized_state_sum, `Levels.Path.state_self_lt,
      `Levels.Path.cond_out, `Levels.Roots.pair_fixed, `Levels.Roots.equivariant_trivial,
      `Levels.Roots.favored, `Levels.Site.mem_bracket, `Levels.Path.trunc_nn,
      `Levels.Path.trunc_step, `Levels.Path.trunc_bounded, `Levels.Path.cond_summable,
      `Levels.Roots.label_onto, `Levels.Roots.label_apply, `Levels.Roots.fibers,
      `Levels.Roots.fixed_card, `Levels.Site.Picard.all_edges, `Levels.Site.Picard.bracket_albanese,
      `Levels.Site.Picard.vanish_local, `Levels.Site.Picard.lift, `Levels.Path.suffix_eq,
      `Levels.Path.suffix_total, `Levels.Path.suffix_sum, `Levels.Site.annihilated,
      `Levels.Site.image, `Levels.Site.image_exact, `Levels.Site.full_test,
      `Levels.Path.gate_limit, `Levels.Path.gate_bound, `Levels.Path.prefix_limit,
      `Levels.Path.prefix_bounded, `Levels.Path.base_summable, `Levels.Path.prefix_lb,
      `Levels.Path.base_total, `Levels.Path.base_sum, `Levels.Primary.bound,
      `Levels.Primary.last, `Levels.Site.first_failure, `Levels.mem_slice,
      `Levels.cardBit, `Levels.card_slice, `Levels.independent_iff] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Levels.width_anti, `Levels.layer_step, `Levels.step_onto,
      `Levels.number_congr, `Levels.number_all, `Levels.number_part,
      `Levels.number_diff, `Levels.number_single, `Levels.number_pos,
      `Levels.Roots.mem_fixed, `Levels.Roots.cycle_count, `Levels.Roots.fixed_sign,
      `Levels.traj_even, `Levels.trajectory_step, `Levels.trace_lift,
      `Levels.trace_zero, `Levels.countAt_eq, `Levels.countAt_zero,
      `Levels.countAt_split, `Levels.double_count, `Levels.Mat.space_dim,
      `Levels.Mat.row_dim, `Levels.Mat.balance, `Levels.Mat.nullity_le,
      `Levels.Mat.range_eq, `Levels.Mat.exists_one, `Levels.Mat.count_rows,
      `Levels.Mat.count_rad, `Levels.Mat.count_forms_pos, `Levels.Mat.head_join,
      `Levels.Mat.rest_join, `Levels.Mat.join_parts, `Levels.Mat.parts,
      `Levels.Mat.border_apply, `Levels.Mat.border_pair, `Levels.cutoff_spec,
      `Levels.width_eq_zero, `Levels.Primary.layer_trivial, `Levels.Primary.width_ends,
      `Levels.Primary.cut, `Levels.Primary.count_end, `Levels.Mat.peel,
      `Levels.Mat.rejoin, `Levels.Mat.forms_succ, `Levels.Mat.mem_border,
      `Levels.Mat.rad_self, `Levels.block_step, `Levels.killed_count,
      `Levels.period_succ, `Levels.exact_count, `Levels.trace_start,
      `Levels.trace_step, `Levels.trace_fiber, `Levels.trace_rec,
      `Levels.count_traces, `Levels.Digits.ends_cons, `Levels.Digits.ends_tail,
      `Levels.Digits.factor_step, `Levels.Digits.factor_extend, `Levels.Digits.weight_eq] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Levels.Digits.weight_step, `Levels.Digits.factor_nn, `Levels.Digits.size_eq,
      `Levels.Mat.head_zero, `Levels.Mat.down, `Levels.Primary.size,
      `Levels.Primary.log_size, `Levels.table_exact, `Levels.toBase_inj,
      `Levels.witness_iff, `Levels.Mat.up, `Levels.Digits.product_total,
      `Levels.Digits.box_sum, `Levels.Digits.to_space, `Levels.Digits.weight_sum,
      `Levels.Digits.controlled, `Levels.Mat.all_pairs, `Levels.Mat.good_count,
      `Levels.Mat.step_count, `Levels.highest_nonzero, `Levels.width_large,
      `Levels.paired_width, `Levels.table_pos, `Levels.period_shift,
      `Levels.width_floor, `Levels.witness_floor, `Levels.Digits.weight_nn,
      `Levels.Digits.exhaustion, `Levels.Digits.bounded, `Levels.Digits.infinite,
      `Levels.Mat.total_pos, `Levels.Mat.total_next, `Levels.Mat.law_nonneg,
      `Levels.Mat.good_prob, `Levels.Mat.bad_prob, `Levels.Mat.law_zero,
      `Levels.Mat.law_step, `Levels.Mat.out, `Levels.Mat.start,
      `Levels.Mat.holding, `Levels.Mat.kernel, `Levels.Mat.wrong_parity,
      `Levels.Mat.kernel_support, `Levels.Mat.forms_card, `Levels.Kummer.filtered_eq,
      `Levels.Kummer.slice_image, `Levels.Kummer.Exact.lift, `Levels.Kummer.Exact.in_layer,
      `Levels.Mat.sum_tally, `Levels.Mat.sum_law, `Levels.Mat.has_law,
      `Levels.Kummer.Exact.splitting, `Levels.Kummer.Exact.rank, `Levels.Kummer.Exact.rank_infty,
      `Levels.StableAt.stable_eq, `Levels.Twist.Good.stable, `Levels.Twist.Good.columns_eq,
      `Levels.Twist.Good.observe_eq, `Levels.Mat.exact_term, `Levels.Mat.grass_moment] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Levels.Mat.radical_bound, `Levels.Mat.point_bound, `Levels.card_cyclic_layer,
      `Levels.width_cyclic, `Levels.Mat.xvalid, `Levels.Mat.gsplit,
      `Levels.Mat.split_inf, `Levels.Mat.shift_inf, `Levels.Mat.t_formula,
      `Levels.Mat.infinite_factors, `Levels.Mat.entrance_split, `Levels.Mat.mainC_pos,
      `Levels.Mat.entrance_pos, `Levels.Mat.entry_limit, `Levels.pi_slice,
      `Levels.width_pi, `Levels.Digits.series_step, `Levels.Digits.segment_step,
      `Levels.Digits.transform, `Levels.Digits.cylinder_step, `Levels.Digits.series_independent,
      `Levels.Digits.segment_independent, `Levels.sum_drop, `Levels.shape_width,
      `Levels.shape_primary, `Levels.shape_traces, `Levels.Path.q_shift,
      `Levels.Path.block_add, `Levels.Path.parity_init, `Levels.Path.entrance_expr,
      `Levels.Path.transition, `Levels.Path.first_limit, `Levels.from_cyclic,
      `Levels.lift_one, `Levels.assemble_single, `Levels.lift_basis,
      `Levels.Path.after_nil, `Levels.Path.after_cons, `Levels.Path.after_eq,
      `Levels.Path.base_cons, `Levels.Path.smith_eq, `Levels.Path.after_normalized,
      `Levels.Path.smith_normalized, `Levels.Path.matrix_self, `Levels.descend_inj,
      `Levels.layer_basis, `Levels.all_rows, `Levels.Path.model_eq,
      `Levels.Path.pre_nil, `Levels.Path.post_nil, `Levels.Path.pre_cons,
      `Levels.Path.post_cons, `Levels.Path.sorted, `Levels.Path.pre_sorted,
      `Levels.Path.post_sorted, `Levels.Path.fill_nil, `Levels.Path.fill_cons,
      `Levels.Path.fill_step, `Levels.Path.fill_head, `Levels.Path.end_fill] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Levels.Path.index_fill, `Levels.Path.next_fill, `Levels.Path.early_fill,
      `Levels.Path.first_fill, `Levels.Path.Hit.unique, `Levels.Path.word_end,
      `Levels.Path.stable_word, `Levels.Path.columns_word, `Levels.Path.cutoff_word,
      `Levels.Path.index_sum, `Levels.Path.order_word, `Levels.Path.width_word,
      `Levels.Path.width_deep, `Levels.Path.order_lower, `Levels.Path.model_multiplicity,
      `Levels.down_one, `Levels.layers_onto, `Levels.Primary.reconstruct,
      `Levels.Primary.iso_of_width, `Levels.Path.up_height, `Levels.Path.up_gate,
      `Levels.Path.block_eq, `Levels.Path.raise_factor, `Levels.Path.plateau_factor,
      `Levels.Path.fill_factor, `Levels.Path.sorted_tail, `Levels.Path.unfill,
      `Levels.Path.fill_unique, `Levels.Path.size_fill, `Levels.Path.seen_limit,
      `Levels.Path.prod_step, `Levels.Path.seen_step, `Levels.sum_total,
      `Levels.rigidity, `Levels.equiv_slice, `Levels.width_iso,
      `Levels.iso_criterion, `Levels.Path.D_mul, `Levels.Path.corner,
      `Levels.Path.up_nonempty, `Levels.Path.raise_ineq, `Levels.Path.atom_nn,
      `Levels.Path.deep_nn, `Levels.Path.deep_le, `Levels.Path.deep_series,
      `Levels.Path.deep_split, `Levels.Path.missed_nn, `Levels.Path.hit_split,
      `Levels.Path.cut, `Levels.Path.atom_eq, `Levels.Path.hit_eq,
      `Levels.Alternating.neg, `Levels.normalize_unit, `Levels.maximal_pair,
      `Levels.rectangle_primary, `Levels.rectangle_width, `Levels.rectangle_size,
      `Levels.rectangle_log, `Levels.floor_iff, `Levels.minimum_shape] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Levels.prod_slice, `Levels.width_sum, `Levels.Path.joint_nn,
      `Levels.Path.joint_le, `Levels.Path.joint_all, `Levels.Path.limit_nn,
      `Levels.Path.limit_le, `Levels.Path.limit_all, `Levels.Path.limit_even,
      `Levels.Path.above_nn, `Levels.Path.above_le, `Levels.Path.omitted_nn,
      `Levels.Path.omitted_le, `Levels.Path.extra_fill, `Levels.Path.above_floor,
      `Levels.Path.omitted_floor, `Levels.Path.cut_joint, `Levels.Path.entry_mul,
      `Levels.Path.post_holds, `Levels.Path.raised_bound, `Levels.mem_perp,
      `Levels.cyclic_val, `Levels.val_kill, `Levels.combine_zero,
      `Levels.combine_onto, `Levels.Path.height_zero, `Levels.Path.height_push,
      `Levels.Path.post_first, `Levels.Path.pre_first, `Levels.Path.post_rank,
      `Levels.Path.forward_bound, `Levels.Path.forward_self, `Levels.Path.restart,
      `Levels.Path.cdf_nil, `Levels.Path.hit_before, `Levels.Path.atom_lower,
      `Levels.Path.deep_lower, `Levels.Path.deep_pos, `Levels.Path.tilt,
      `Levels.Path.tilt_sum, `Levels.Path.omit_sum, `Levels.Path.first_hit,
      `Levels.Path.W_tilt, `Levels.Path.pre_pgf, `Levels.Path.post_pgf,
      `Levels.Path.pgf_formula, `Levels.Path.high_cons, `Levels.Path.highWord_eq,
      `Levels.Path.highWord_fill, `Levels.Path.chop, `Levels.Path.cut_high,
      `Levels.Path.up_size, `Levels.Path.repeats, `Levels.Path.stitch_back,
      `Levels.Path.putBack_size, `Levels.Digits.factor_tilt, `Levels.Digits.weight_tilt,
      `Levels.Digits.series_pgf, `Levels.Digits.segment_pgf, `Levels.Digits.geometric_sum] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Levels.restrict_alt, `Levels.restrict_primary, `Levels.restrict_separates,
      `Levels.combine_bijective, `Levels.perp_smaller, `Levels.Path.post_zero,
      `Levels.Path.peel, `Levels.Path.start_peel, `Levels.Path.next_peel,
      `Levels.Path.forward_nn, `Levels.Path.forward_le, `Levels.Path.propagation,
      `Levels.Path.deep_step, `Levels.Path.crude, `Levels.Path.hold_step,
      `Levels.decompose, `Levels.Hyperbolic.paired, `Levels.Twist.Good.paired,
      `Levels.Path.gap, `Levels.Path.Kpos, `Levels.Path.budget_pos,
      `Levels.Path.level, `Levels.Path.level_step, `Levels.Path.convolution,
      `Levels.Path.over, `Levels.Path.g_compare, `Levels.Path.strong,
      `Levels.Path.gain_lower, `Levels.Path.gain_pos, `Levels.Path.forward_ge,
      `Levels.Path.forward_next, `Levels.Path.gain_le, `Levels.Path.first_high,
      `Levels.Path.prefix_law, `Levels.Path.tilted_prefix, `Levels.Path.before_sum,
      `Levels.axis_killed, `Levels.axis_member, `Levels.test_components,
      `Levels.layer_slice, `Levels.width_shift, `Levels.residual_class,
      `Levels.Path.rate, `Levels.Path.ratio, `Levels.Path.tail_constant,
      `Levels.Path.missed_bound, `Levels.Path.scaled_omission, `Levels.Path.sum_error,
      `Levels.Path.deep_estimate, `Levels.Path.normalized_limit, `Levels.Path.vanishing_ratio,
      `Levels.Path.backward, `Levels.Path.scaled_limit, `Levels.Path.mass_division,
      `Levels.Path.perturb, `Levels.Path.low, `Levels.Path.joint_estimate,
      `Levels.Path.conditional_estimate, `Levels.Hyperbolic.hidden, `Levels.Hyperbolic.prescribe] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Levels.Path.mixed_le, `Levels.Path.mixed_start, `Levels.Path.mixed_atom,
      `Levels.Path.mixed_step, `Levels.Path.mixed_ge, `Levels.Path.increment,
      `Levels.Path.gain_floor, `Levels.Path.packed_bound, `Levels.Path.overshoot_embeds,
      `Levels.Path.dominated, `Levels.Path.signed, `Levels.Constants.Reciprocity.root,
      `Levels.ConstantMaps.Exact.subtract, `Levels.Path.rejoin, `Levels.Path.view_eq,
      `Levels.Path.index_up, `Levels.Path.index_pad, `Levels.Path.top_up,
      `Levels.Path.view_fill, `Levels.Path.view_above, `Levels.ConstantMaps.Exact.lift,
      `Levels.Site.Foundations.realizes, `Levels.Site.Foundations.inputs, `Levels.Site.Foundations.full,
      `Levels.Twist.Base.good, `Levels.Path.variation_le, `Levels.Path.le_variation,
      `Levels.Path.compare_complement, `Levels.Path.joint_complement, `Levels.Path.limit_complement,
      `Levels.Path.distance_bound, `Levels.Path.tv_upper, `Levels.Path.tv_lower,
      `Levels.Path.second_pos, `Levels.Path.second_mul, `Levels.Path.deficit_lower,
      `Levels.Path.atom_err, `Levels.Path.gain_estimate, `Levels.Mass.deficit_ub,
      `Levels.Mass.deficit_bound, `Levels.Mass.single_deficit, `Levels.Path.secondary_pos,
      `Levels.Path.two_terms, `Levels.Path.sharp_probability, `Levels.Path.leading_scaled,
      `Levels.Path.land_lower, `Levels.Path.run_lower, `Levels.Path.exit_lower,
      `Levels.Path.later_exit, `Levels.Path.size_zero, `Levels.Path.zero_atom,
      `Levels.Path.zero_pos, `Levels.Path.bulk, `Levels.Path.sharp_variation,
      `Levels.Path.tv_all_lower, `Levels.Path.tv_all_upper, `Levels.frequency_same,
      `Levels.frequency_nn, `Levels.frequency_mono, `Levels.frequency_pos] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Levels.Batch.deep_nn, `Levels.Batch.joint_nn, `Levels.Batch.joint_le,
      `Levels.Batch.exists_twist, `Levels.Path.both_le, `Levels.Path.both_complement,
      `Levels.Path.independent_complement, `Levels.Path.view_inverse, `Levels.Path.both_dominated,
      `Levels.Path.profile_distance, `Levels.Path.full_upper, `Levels.Batch.SequenceBound.nn,
      `Levels.Batch.period, `Levels.Batch.deep_eq, `Levels.Batch.joint_eq,
      `Levels.Batch.event_floor, `Levels.Batch.report_error, `Levels.Batch.joint_law,
      `Levels.Batch.deep_transfer, `Levels.Batch.excess_transfer, `Levels.Path.left_atom,
      `Levels.Path.left_cdf, `Levels.Path.left_limit, `Levels.Path.full_lower,
      `Levels.Path.sharp_profile, `Levels.Path.profile_upper, `Levels.Path.restore_output,
      `Levels.Path.joint_independence, `Levels.Path.ideal_rank, `Levels.Mass.map_prob,
      `Levels.Mass.uniform_prob, `Levels.Mass.l1, `Levels.delay_iff,
      `Levels.Batch.delay_event, `Levels.Path.run_tail, `Levels.Path.run_atom,
      `Levels.Batch.probability, `Levels.Batch.next_term, `Levels.Batch.low_order,
      `Levels.Batch.positive, `Levels.Batch.conditional_transfer, `Levels.Batch.conditional,
      `Levels.Batch.period_probability, `Levels.Path.seen_zero, `Levels.Path.rank_cast,
      `Levels.Path.next_prefix, `Levels.Path.chain_prefix, `Levels.Path.chain_limit,
      `Levels.Path.raw_eq, `Levels.Batch.compare_tv, `Levels.Batch.difference,
      `Levels.Batch.relative_difference, `Levels.Batch.relative_probability, `Levels.Batch.empirical_zero,
      `Levels.Batch.chain_zero, `Levels.Batch.Pointwise.events, `Levels.Path.run_prob,
      `Levels.Path.run_gain, `Levels.Path.run_ge, `Levels.Path.run_le] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Levels.Family.seed_matches, `Levels.Family.trivial_eligible, `Levels.Family.ramified_unique,
      `Levels.Family.Arithmetic.on_sample, `Levels.Family.Smith.parity, `Levels.Batch.recover,
      `Levels.Batch.profile_transfer, `Levels.Batch.profile_conditional, `Levels.Batch.profile_compare,
      `Levels.Batch.profile_upper_bound, `Levels.Batch.output_upper_bound, `Levels.Path.run_distance,
      `Levels.Path.run_exact, `Levels.Path.run_sharp, `Levels.Family.full_sequence,
      `Levels.Family.uniform, `Levels.Family.uniform_two, `Levels.Family.uniform_conditional,
      `Levels.Family.uniform_low, `Levels.Family.uniform_period, `Levels.Family.eventually_positive,
      `Levels.Family.relative_asymptotic, `Levels.Family.probability_second, `Levels.Family.conditional_sharp,
      `Levels.Family.conditional_limit, `Levels.Family.rare_witnesses, `Levels.Family.conditional_geometric,
      `Levels.first_at, `Levels.Batch.shape_prob, `Levels.Batch.shape_error,
      `Levels.Batch.shape_exists, `Levels.Family.uniform_profile, `Levels.Family.uniform_report,
      `Levels.Family.profile_sharp, `Levels.Family.profile_limit, `Levels.Batch.delay_transfer,
      `Levels.Batch.delay_conditional, `Levels.Batch.delay_compare, `Levels.Family.shape_estimate,
      `Levels.Family.prescribed, `Levels.Family.shape_limit, `Levels.Family.delay_sharp,
      `Levels.Family.L1Estimate.events, `Levels.Family.L1Estimate.joint, `Levels.Family.L1Estimate.profile,
      `Levels.Path.t_add, `Levels.Path.split_A, `Levels.Path.limit_one,
      `Levels.Path.inf_mono, `Levels.Path.A_first, `Levels.Path.inf_first,
      `Levels.Path.inf_tail, `Levels.Path.inf_second, `Levels.Path.chance_nonempty,
      `Levels.Path.leadingWide_pos, `Levels.Path.empty_gap, `Levels.Path.g_above,
      `Levels.Path.g_squeeze, `Levels.Path.dInf_le, `Levels.Path.aInf_lower] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Levels.Path.entrance_below, `Levels.Path.entrance_ratio, `Levels.Path.A_remainder,
      `Levels.Path.flat_criterion, `Levels.Path.graph_test, `Levels.Path.flat_residual,
      `Levels.Path.flat_only, `Levels.Path.flat_upper, `Levels.Path.flat_lower,
      `Levels.Path.flat_pos, `Levels.Path.flat_defect, `Levels.Path.flat_empty,
      `Levels.Path.flat_nonempty, `Levels.Path.renewal_rate, `Levels.Path.wide_main,
      `Levels.Path.pow_floor, `Levels.Path.normalize_pow, `Levels.Path.wide_floor,
      `Levels.Path.wide_model, `Levels.Path.flat_push, `Levels.Path.share_le,
      `Levels.Path.graph_equal, `Levels.Path.graph_gap, `Levels.Path.renewal_complement,
      `Levels.Path.negative_side, `Levels.Path.renewal_bound, `Levels.Path.renewal_exact,
      `Levels.Path.renewal_expansion, `Levels.Path.bits_zero, `Levels.Path.shape_zero,
      `Levels.Path.record_zero, `Levels.Path.marginal_upper, `Levels.Path.marginal_lower,
      `Levels.Path.marginal_expansion, `Levels.Batch.residual_transfer, `Levels.Batch.ordinary_transfer,
      `Levels.Batch.renewal_transfer, `Levels.Batch.compare_both, `Levels.Batch.compare_projected,
      `Levels.Batch.transfer_cost, `Levels.Batch.width_probability, `Levels.Batch.width_positive,
      `Levels.Batch.residual_estimate, `Levels.choose_square, `Levels.wide_exponent,
      `Levels.WideWindow.horizon, `Levels.WideWindow.vanishes, `Levels.WideWindow.error,
      `Levels.WideWindow.negligible, `Levels.Family.wide_limit, `Levels.Family.wide_positive,
      `Levels.Family.wide_probability, `Levels.Family.residual_ratio, `Levels.Family.residual_convergence,
      `Levels.Article.eligible_iff, `Levels.Article.detection, `Levels.Article.trajectory_image,
      `Levels.Article.period_table, `Levels.Article.residual_group, `Levels.Article.arithmetic] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Levels.Article.comparison, `Levels.Article.joint, `Levels.Article.rare,
      `Levels.Article.orders, `Levels.Article.sharp, `Levels.Article.wide,
      `Levels.Article.remaining] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  let task : Lean.CollectAxioms.M Unit := do
    for (name, _) in decls do
      Lean.CollectAxioms.collect name
  let (_, s) := (task.run verified).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundation list {s.axioms}"
  IO.println s!"Kernel replay OK for {modules.toList.length} modules, {decls.size} distinct declarations and {proofs} theorem entries. Exact repeats = {repeats}."
  IO.println "All replayed declarations together use [propext, Classical.choice, Quot.sound]."
