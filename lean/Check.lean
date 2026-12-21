import Conventions

/-! All definitions, theorem statements and dependency lists in import order. -/

#print Levels.Bit
#print Levels.Vect
#print Levels.Forms
#print Levels.Alt
#print Levels.Mat.x
#print Levels.Mat.Q
#print Levels.Mat.q
#print Levels.Mat.t
#print Levels.multiples
#print Levels.layer
#print Levels.residueOrder
#print Levels.trajectory
#print Levels.Values
#print Levels.unitValue
#print Levels.Pairing
#print Levels.Alternating
#print Levels.Roots.Letter
#print Levels.Roots.total
#print Levels.Roots.Aug
#print Levels.Roots.Point
#print Levels.Roots.proj
#print Levels.Roots.atom
#print Levels.pay
#print Levels.Mass
#print Levels.Mass.prob
#print Levels.Mat.gprod
#print Levels.Mat.D
#print Levels.Mat.A
#print Levels.rows
#print Levels.scale
#print Levels.eta
#print Levels.Window
#print Levels.Mat.entry
#print Levels.Mat.frames
#print Levels.Mat.grass
#print Levels.Mat.gInf
#print Levels.Mat.dInf
#print Levels.Mat.aInf
#print Levels.Mat.Admissible
#print Levels.Mass.prod
#print Levels.Roots.move
#print Levels.Roots.gap
#print Levels.Roots.weil
#print Levels.Mat.gaussian
#print Levels.Mat.blockWeight
#print Levels.Mat.term
#print Levels.Roots.changeForm
#print Levels.Roots.InvariantCoset
#print Levels.Mass.score
#print Levels.Mass.pgf
#print Levels.Mat.series
#print Levels.Roots.Stable
#print Levels.Transport
#print Levels.Divisible
#print Levels.TwoKernel
#print Levels.Path.Word
#print Levels.Path.height
#print Levels.Path.index
#print Levels.Path.size
#print Levels.Path.gate
#print Levels.Path.W
#print Levels.Path.cond
#print Levels.Path.state
#print Levels.Path.base
#print Levels.Geometry
#print Levels.Geometry.Exact
#print Levels.Path.heads
#print Levels.Site
#print Levels.Site.Albanese
#print Levels.Site.bracket
#print Levels.Site.Pass
#print Levels.Site.Survives
#print Levels.Site.Picard
#print Levels.Site.Creutz
#print Levels.Site.Comparison
#print Levels.Site.Realizes
#print Levels.Path.trunc
#print Levels.Roots.Label
#print Levels.Roots.label
#print Levels.Roots.FixedFull
#print Levels.Primary
#print Levels.Site.Inputs
#print Levels.torsion
#print Levels.slice
#print Levels.width
#print Levels.IndependentAt
#print Levels.number
#print Levels.Roots.fixedSpace
#print Levels.Roots.fixedSplit
#print Levels.Trace
#print Levels.liftTrace
#print Levels.countAt
#print Levels.Mat.Space
#print Levels.Mat.Form
#print Levels.Mat.Row
#print Levels.Mat.rad
#print Levels.Mat.nullity
#print Levels.Mat.head
#print Levels.Mat.rest
#print Levels.Mat.join
#print Levels.Mat.injectOld
#print Levels.Mat.border
#print Levels.Ends
#print Levels.cutoff
#print Levels.Mat.restrictOld
#print Levels.Mat.extra
#print Levels.Mat.borderEquiv
#print Levels.block
#print Levels.table
#print Levels.massLog
#print Levels.traceRec
#print Levels.allTraces
#print Levels.Digits.Space
#print Levels.Digits.Box
#print Levels.Digits.appendOne
#print Levels.Digits.omitOne
#print Levels.Digits.splitBox
#print Levels.Digits.split
#print Levels.Digits.factor
#print Levels.Digits.weight
#print Levels.Digits.size
#print Levels.Mat.downEquiv
#print Levels.Marked
#print Levels.survivors
#print Levels.witnesses
#print Levels.valid
#print Levels.toBase
#print Levels.Mat.upEquiv
#print Levels.Digits.embed
#print Levels.Mat.total
#print Levels.Mat.tally
#print Levels.Mat.good
#print Levels.Mat.bad
#print Levels.Separates
#print Levels.Digits.series
#print Levels.Digits.segment
#print Levels.Mat.law
#print Levels.Kummer
#print Levels.Kummer.Exact
#print Levels.Kummer.filtered
#print Levels.Kummer.ranks
#print Levels.StableAt
#print Levels.stable
#print Levels.columns
#print Levels.Report
#print Levels.report
#print Levels.Twist
#print Levels.Twist.observe
#print Levels.Twist.Good
#print Levels.Cyc
#print Levels.Mat.entrance
#print Levels.Mat.mainC
#print Levels.Digits.geom
#print Levels.Digits.cylinder
#print Levels.Shape
#print Levels.assemble
#print Levels.Path.after
#print Levels.Path.smith
#print Levels.descend
#print Levels.Row
#print Levels.Path.pre
#print Levels.Path.post
#print Levels.Path.model
#print Levels.Path.up
#print Levels.Path.fill
#print Levels.Path.Hit
#print Levels.Path.encode
#print Levels.ontoLayer
#print Levels.Path.seen
#print Levels.Path.transitionProduct
#print Levels.Path.deep
#print Levels.Path.atom
#print Levels.Path.pair
#print Levels.Path.prefixCDF
#print Levels.Path.missed
#print Levels.Path.hit
#print Levels.Rectangle
#print Levels.Path.excess
#print Levels.Path.extra
#print Levels.Path.joint
#print Levels.Path.above
#print Levels.Path.limitLaw
#print Levels.Path.omitted
#print Levels.Path.givenDeep
#print Levels.perp
#print Levels.combine
#print Levels.Path.forward
#print Levels.Path.highWord
#print Levels.Path.restitch
#print Levels.Path.putBack
#print Levels.Digits.subtotal
#print Levels.Digits.geometricLaw
#print Levels.restrictPair
#print Levels.Path.startRank
#print Levels.Hyperbolic
#print Levels.Path.high
#print Levels.Path.K
#print Levels.Path.budget
#print Levels.Path.gain
#print Levels.Path.mixed
#print Levels.Constants
#print Levels.Constants.Reciprocity
#print Levels.ConstantMaps
#print Levels.ConstantMaps.Exact
#print Levels.Path.Profile
#print Levels.Path.trim
#print Levels.Path.join
#print Levels.Path.view
#print Levels.Path.ideal
#print Levels.Site.Foundations
#print Levels.Twist.Base
#print Levels.Path.variation
#print Levels.Path.discrepancy
#print Levels.Path.tv
#print Levels.Path.second
#print Levels.Path.secondaryError
#print Levels.frequency
#print Levels.Batch
#print Levels.Batch.SequenceBound
#print Levels.Batch.Arithmetic
#print Levels.Batch.readout
#print Levels.Batch.event
#print Levels.Batch.deepProb
#print Levels.Batch.orderExcess
#print Levels.Batch.jointProb
#print Levels.Batch.condLaw
#print Levels.Batch.condTV
#print Levels.Batch.anyPeriod
#print Levels.target
#print Levels.Path.reconnect
#print Levels.Path.bothMass
#print Levels.Path.conditioned
#print Levels.Path.independent
#print Levels.Path.fullTV
#print Levels.Path.emptyTop
#print Levels.Path.rebuild
#print Levels.Mass.map
#print Levels.Mass.uniform
#print Levels.delay
#print Levels.Path.runLength
#print Levels.Path.runJoint
#print Levels.Path.runLaw
#print Levels.Path.raw
#print Levels.Batch.Pointwise
#print Levels.Path.waiting
#print Levels.Path.runMass
#print Levels.Quadratic
#print Levels.Quadratic.trivialChar
#print Levels.Family
#print Levels.Family.matchesAtS
#print Levels.Family.ramified
#print Levels.Family.eligible
#print Levels.Family.sample
#print Levels.Family.Arithmetic
#print Levels.Family.Smith
#print Levels.Batch.profileMass
#print Levels.Batch.profileLaw
#print Levels.Batch.profileTV
#print Levels.Batch.conditionalReport
#print Levels.Path.runTV
#print Levels.Batch.shapeProb
#print Levels.Batch.delayMass
#print Levels.Batch.delayLaw
#print Levels.Batch.delayTV
#print Levels.Family.L1Estimate
#print Levels.Path.leadingWide
#print Levels.Path.Record
#print Levels.Path.rest
#print Levels.Path.initial
#print Levels.Path.residual
#print Levels.Path.original
#print Levels.Path.onGraph
#print Levels.Path.flatWeight
#print Levels.Path.renewal
#print Levels.Path.ordinary
#print Levels.Path.share
#print Levels.Path.renewalError
#print Levels.Path.renewalTV
#print Levels.Path.ReadsZero
#print Levels.Path.project
#print Levels.Path.projectedTV
#print Levels.Batch.residualMass
#print Levels.Batch.residualLaw
#print Levels.Batch.usualLaw
#print Levels.Batch.residualTV
#print Levels.WideWindow
#print Levels.Article.Inputs

#check Levels.bitPair
#check Levels.bitSame
#check Levels.Alt.flip
#check Levels.binaryModulePair
#check Levels.Mat.xpos
#check Levels.Mat.xlt
#check Levels.Mat.Qpos
#check Levels.Mat.Qlt
#check Levels.Mat.x2
#check Levels.Mat.xpow
#check Levels.Mat.xpow_le
#check Levels.Mat.xpow_lt
#check Levels.Mat.Qpow
#check Levels.Mat.Qpow_le
#check Levels.Mat.Qpow_lt
#check Levels.Mat.xpow_two
#check Levels.Mat.qpos
#check Levels.Mat.qle
#check Levels.Mat.qzero
#check Levels.Mat.qone
#check Levels.Mat.tpos
#check Levels.Mat.tlt
#check Levels.Mat.qstep
#check Levels.Mat.qnext
#check Levels.Mat.tnext
#check Levels.Mat.q_ratio
#check Levels.Mat.qlt
#check Levels.Mat.margin
#check Levels.mem_mult
#check Levels.residue_dvd
#check Levels.residue_dvd_int
#check Levels.order_one
#check Levels.residue_one
#check Levels.residue_order_pos
#check Levels.layer_zero
#check Levels.layer_anti
#check Levels.unit_order
#check Levels.value_span
#check Levels.eval_annihilator
#check Levels.unit_zero_iff
#check Levels.Roots.zeroSum
#check Levels.Roots.dim_aug
#check Levels.Roots.oddMany
#check Levels.Roots.proj_point
#check Levels.Roots.atom_apply
#check Levels.Roots.expand
#check Levels.finite_character
#check Levels.pay_yes
#check Levels.pay_no
#check Levels.pay_zero
#check Levels.pay_nonneg
#check Levels.pay_le
#check Levels.Mass.summable
#check Levels.Mass.nn_prob
#check Levels.Mass.le_one
#check Levels.Mass.congr
#check Levels.Mass.mono
#check Levels.Mass.split
#check Levels.Mass.point
#check Levels.Mass.all
#check Levels.Mass.none
#check Levels.Mat.gzero
#check Levels.Mat.Dzero
#check Levels.Mat.Azero
#check Levels.Mat.gstep
#check Levels.Mat.Dstep
#check Levels.Mat.Astep
#check Levels.Mat.Astart
#check Levels.Mat.gpos
#check Levels.Mat.Dpos
#check Levels.Mat.ganti
#check Levels.Mat.Danti
#check Levels.Mat.gle
#check Levels.Mat.Dle
#check Levels.Mat.Apos
#check Levels.Mat.Aanti
#check Levels.Mat.glower_tail
#check Levels.Mat.glower
#check Levels.two_rows
#check Levels.scale_top
#check Levels.eta_pos
#check Levels.eta_zero
#check Levels.Window.ratio
#check Levels.Window.error
#check Levels.Mat.entry_pos
#check Levels.Mat.diag
#check Levels.Mat.origin_step
#check Levels.Mat.entry_step
#check Levels.Mat.frames_pos
#check Levels.Mat.frames_factor
#check Levels.Mat.frames_ratio
#check Levels.Mat.Admissible.lt
#check Levels.Mat.Admissible.shift
#check Levels.Mat.Admissible.tilt
#check Levels.Mat.tvalid
#check Levels.Mat.le_D
#check Levels.Mat.le_A
#check Levels.Mat.glimit
#check Levels.Mat.Dlimit
#check Levels.Mat.Alimit
#check Levels.Mat.gInf_lower
#check Levels.Mat.gInf_pos
#check Levels.Mat.dInf_pos
#check Levels.Mat.aInf_pos
#check Levels.Mat.aInf_le
#check Levels.Mat.grow
#check Levels.prod_sum
#check Levels.Mass.rectangle
#check Levels.Mass.left
#check Levels.Mass.right
#check Levels.Mass.sum_of_fibers
#check Levels.Roots.move_apply
#check Levels.Roots.move_project
#check Levels.Roots.move_atom
#check Levels.Roots.swap_expand
#check Levels.Roots.weil_alt
#check Levels.Roots.weil_atom
#check Levels.Roots.weil_injective
#check Levels.Roots.rank_weil
#check Levels.Roots.atom_pair
#check Levels.pay_ne
#check Levels.Mass.push
#check Levels.Mass.tail
#check Levels.Mass.tail_all
#check Levels.Mass.total_split
#check Levels.Mass.sum_small
#check Levels.Mass.cdf
#check Levels.Mass.cdf_add
#check Levels.Mat.gaussian_zero
#check Levels.Mat.gaussian_self
#check Levels.Mat.block_zero
#check Levels.Mat.term_zero
#check Levels.Mat.term_out
#check Levels.Mat.gaussian_nn
#check Levels.Mat.block_nn
#check Levels.Mat.term_nn
#check Levels.Mat.gaussian_step
#check Levels.Mat.grass_product
#check Levels.Mat.grass_ge
#check Levels.Mat.ratio_bound
#check Levels.Mat.grass_le
#check Levels.Mat.q_add
#check Levels.Roots.change_usage
#check Levels.Roots.swap_rank
#check Levels.Roots.swap_fix
#check Levels.Mass.score_zero
#check Levels.Mass.score_sum
#check Levels.Mass.pgf_sum
#check Levels.Mass.score_nn
#check Levels.Mass.score_le
#check Levels.Mass.score_step
#check Levels.Mass.product_pgf
#check Levels.Mass.embed
#check Levels.Roots.same_row
#check Levels.Roots.off_diagonal
#check Levels.Roots.ext_atom
#check Levels.Roots.invariant_zero
#check Levels.Mat.block_succ
#check Levels.Mat.block_shift
#check Levels.Mat.term_step
#check Levels.Mat.series_step
#check Levels.Mat.partition_identity
#check Levels.Mass.coeff_le
#check Levels.Mass.coefficients
#check Levels.Mass.pgf_law
#check Levels.Roots.gap_zero
#check Levels.Roots.no_invariants
#check Levels.Roots.pair_in
#check Levels.Roots.irreducible
#check Levels.Transport.mul_nat
#check Levels.Transport.fixed
#check Levels.fixed_doubling
#check Levels.Path.height_nil
#check Levels.Path.height_cons
#check Levels.Path.index_zero
#check Levels.Path.index_nil
#check Levels.Path.index_succ
#check Levels.Path.size_nil
#check Levels.Path.size_cons
#check Levels.Path.size_append
#check Levels.Path.length_le_size
#check Levels.Path.index_pos
#check Levels.Path.W_empty
#check Levels.Path.W_head
#check Levels.Path.gate_nn
#check Levels.Path.Wnn
#check Levels.Path.cond_nn
#check Levels.Path.base_nn
#check Levels.Path.base_nil
#check Levels.Path.cond_nil
#check Levels.Path.state_zero
#check Levels.Path.state_out
#check Levels.Path.state_nn
#check Levels.Geometry.Exact.no_two
#check Levels.Geometry.Exact.vanishing
#check Levels.Path.sum_heads
#check Levels.Roots.universal_zero
#check Levels.Path.cond_cons
#check Levels.Path.state_sum
#check Levels.Path.normalized_state_sum
#check Levels.Path.state_self_lt
#check Levels.Path.cond_out
#check Levels.Roots.pair_fixed
#check Levels.Roots.equivariant_trivial
#check Levels.Roots.favored
#check Levels.Site.mem_bracket
#check Levels.Path.trunc_nn
#check Levels.Path.trunc_step
#check Levels.Path.trunc_bounded
#check Levels.Path.cond_summable
#check Levels.Roots.label_onto
#check Levels.Roots.label_apply
#check Levels.Roots.fibers
#check Levels.Roots.fixed_card
#check Levels.Site.Picard.all_edges
#check Levels.Site.Picard.bracket_albanese
#check Levels.Site.Picard.vanish_local
#check Levels.Site.Picard.lift
#check Levels.Path.suffix_eq
#check Levels.Path.suffix_total
#check Levels.Path.suffix_sum
#check Levels.Site.annihilated
#check Levels.Site.image
#check Levels.Site.image_exact
#check Levels.Site.full_test
#check Levels.Path.gate_limit
#check Levels.Path.gate_bound
#check Levels.Path.prefix_limit
#check Levels.Path.prefix_bounded
#check Levels.Path.base_summable
#check Levels.Path.prefix_lb
#check Levels.Path.base_total
#check Levels.Path.base_sum
#check Levels.Primary.bound
#check Levels.Primary.last
#check Levels.Site.first_failure
#check Levels.mem_slice
#check Levels.cardBit
#check Levels.card_slice
#check Levels.independent_iff
#check Levels.width_anti
#check Levels.layer_step
#check Levels.step_onto
#check Levels.number_congr
#check Levels.number_all
#check Levels.number_part
#check Levels.number_diff
#check Levels.number_single
#check Levels.number_pos
#check Levels.Roots.mem_fixed
#check Levels.Roots.cycle_count
#check Levels.Roots.fixed_sign
#check Levels.traj_even
#check Levels.trajectory_step
#check Levels.trace_lift
#check Levels.trace_zero
#check Levels.countAt_eq
#check Levels.countAt_zero
#check Levels.countAt_split
#check Levels.double_count
#check Levels.Mat.space_dim
#check Levels.Mat.row_dim
#check Levels.Mat.balance
#check Levels.Mat.nullity_le
#check Levels.Mat.range_eq
#check Levels.Mat.exists_one
#check Levels.Mat.count_rows
#check Levels.Mat.count_rad
#check Levels.Mat.count_forms_pos
#check Levels.Mat.head_join
#check Levels.Mat.rest_join
#check Levels.Mat.join_parts
#check Levels.Mat.parts
#check Levels.Mat.border_apply
#check Levels.Mat.border_pair
#check Levels.cutoff_spec
#check Levels.width_eq_zero
#check Levels.Primary.layer_trivial
#check Levels.Primary.width_ends
#check Levels.Primary.cut
#check Levels.Primary.count_end
#check Levels.Mat.peel
#check Levels.Mat.rejoin
#check Levels.Mat.forms_succ
#check Levels.Mat.mem_border
#check Levels.Mat.rad_self
#check Levels.block_step
#check Levels.killed_count
#check Levels.period_succ
#check Levels.exact_count
#check Levels.trace_start
#check Levels.trace_step
#check Levels.trace_fiber
#check Levels.trace_rec
#check Levels.count_traces
#check Levels.Digits.ends_cons
#check Levels.Digits.ends_tail
#check Levels.Digits.factor_step
#check Levels.Digits.factor_extend
#check Levels.Digits.weight_eq
#check Levels.Digits.weight_step
#check Levels.Digits.factor_nn
#check Levels.Digits.size_eq
#check Levels.Mat.head_zero
#check Levels.Mat.down
#check Levels.Primary.size
#check Levels.Primary.log_size
#check Levels.table_exact
#check Levels.toBase_inj
#check Levels.witness_iff
#check Levels.Mat.up
#check Levels.Digits.product_total
#check Levels.Digits.box_sum
#check Levels.Digits.to_space
#check Levels.Digits.weight_sum
#check Levels.Digits.controlled
#check Levels.Mat.all_pairs
#check Levels.Mat.good_count
#check Levels.Mat.step_count
#check Levels.highest_nonzero
#check Levels.width_large
#check Levels.paired_width
#check Levels.table_pos
#check Levels.period_shift
#check Levels.width_floor
#check Levels.witness_floor
#check Levels.Digits.weight_nn
#check Levels.Digits.exhaustion
#check Levels.Digits.bounded
#check Levels.Digits.infinite
#check Levels.Mat.total_pos
#check Levels.Mat.total_next
#check Levels.Mat.law_nonneg
#check Levels.Mat.good_prob
#check Levels.Mat.bad_prob
#check Levels.Mat.law_zero
#check Levels.Mat.law_step
#check Levels.Mat.out
#check Levels.Mat.start
#check Levels.Mat.holding
#check Levels.Mat.kernel
#check Levels.Mat.wrong_parity
#check Levels.Mat.kernel_support
#check Levels.Mat.forms_card
#check Levels.Kummer.filtered_eq
#check Levels.Kummer.slice_image
#check Levels.Kummer.Exact.lift
#check Levels.Kummer.Exact.in_layer
#check Levels.Mat.sum_tally
#check Levels.Mat.sum_law
#check Levels.Mat.has_law
#check Levels.Kummer.Exact.splitting
#check Levels.Kummer.Exact.rank
#check Levels.Kummer.Exact.rank_infty
#check Levels.StableAt.stable_eq
#check Levels.Twist.Good.stable
#check Levels.Twist.Good.columns_eq
#check Levels.Twist.Good.observe_eq
#check Levels.Mat.exact_term
#check Levels.Mat.grass_moment
#check Levels.Mat.radical_bound
#check Levels.Mat.point_bound
#check Levels.card_cyclic_layer
#check Levels.width_cyclic
#check Levels.Mat.xvalid
#check Levels.Mat.gsplit
#check Levels.Mat.split_inf
#check Levels.Mat.shift_inf
#check Levels.Mat.t_formula
#check Levels.Mat.infinite_factors
#check Levels.Mat.entrance_split
#check Levels.Mat.mainC_pos
#check Levels.Mat.entrance_pos
#check Levels.Mat.entry_limit
#check Levels.pi_slice
#check Levels.width_pi
#check Levels.Digits.series_step
#check Levels.Digits.segment_step
#check Levels.Digits.transform
#check Levels.Digits.cylinder_step
#check Levels.Digits.series_independent
#check Levels.Digits.segment_independent
#check Levels.sum_drop
#check Levels.shape_width
#check Levels.shape_primary
#check Levels.shape_traces
#check Levels.Path.q_shift
#check Levels.Path.block_add
#check Levels.Path.parity_init
#check Levels.Path.entrance_expr
#check Levels.Path.transition
#check Levels.Path.first_limit
#check Levels.from_cyclic
#check Levels.lift_one
#check Levels.assemble_single
#check Levels.lift_basis
#check Levels.Path.after_nil
#check Levels.Path.after_cons
#check Levels.Path.after_eq
#check Levels.Path.base_cons
#check Levels.Path.smith_eq
#check Levels.Path.after_normalized
#check Levels.Path.smith_normalized
#check Levels.Path.matrix_self
#check Levels.descend_inj
#check Levels.layer_basis
#check Levels.all_rows
#check Levels.Path.model_eq
#check Levels.Path.pre_nil
#check Levels.Path.post_nil
#check Levels.Path.pre_cons
#check Levels.Path.post_cons
#check Levels.Path.sorted
#check Levels.Path.pre_sorted
#check Levels.Path.post_sorted
#check Levels.Path.fill_nil
#check Levels.Path.fill_cons
#check Levels.Path.fill_step
#check Levels.Path.fill_head
#check Levels.Path.end_fill
#check Levels.Path.index_fill
#check Levels.Path.next_fill
#check Levels.Path.early_fill
#check Levels.Path.first_fill
#check Levels.Path.Hit.unique
#check Levels.Path.word_end
#check Levels.Path.stable_word
#check Levels.Path.columns_word
#check Levels.Path.cutoff_word
#check Levels.Path.index_sum
#check Levels.Path.order_word
#check Levels.Path.width_word
#check Levels.Path.width_deep
#check Levels.Path.order_lower
#check Levels.Path.model_multiplicity
#check Levels.down_one
#check Levels.layers_onto
#check Levels.Primary.reconstruct
#check Levels.Primary.iso_of_width
#check Levels.Path.up_height
#check Levels.Path.up_gate
#check Levels.Path.block_eq
#check Levels.Path.raise_factor
#check Levels.Path.plateau_factor
#check Levels.Path.fill_factor
#check Levels.Path.sorted_tail
#check Levels.Path.unfill
#check Levels.Path.fill_unique
#check Levels.Path.size_fill
#check Levels.Path.seen_limit
#check Levels.Path.prod_step
#check Levels.Path.seen_step
#check Levels.sum_total
#check Levels.rigidity
#check Levels.equiv_slice
#check Levels.width_iso
#check Levels.iso_criterion
#check Levels.Path.D_mul
#check Levels.Path.corner
#check Levels.Path.up_nonempty
#check Levels.Path.raise_ineq
#check Levels.Path.atom_nn
#check Levels.Path.deep_nn
#check Levels.Path.deep_le
#check Levels.Path.deep_series
#check Levels.Path.deep_split
#check Levels.Path.missed_nn
#check Levels.Path.hit_split
#check Levels.Path.cut
#check Levels.Path.atom_eq
#check Levels.Path.hit_eq
#check Levels.Alternating.neg
#check Levels.normalize_unit
#check Levels.maximal_pair
#check Levels.rectangle_primary
#check Levels.rectangle_width
#check Levels.rectangle_size
#check Levels.rectangle_log
#check Levels.floor_iff
#check Levels.minimum_shape
#check Levels.prod_slice
#check Levels.width_sum
#check Levels.Path.joint_nn
#check Levels.Path.joint_le
#check Levels.Path.joint_all
#check Levels.Path.limit_nn
#check Levels.Path.limit_le
#check Levels.Path.limit_all
#check Levels.Path.limit_even
#check Levels.Path.above_nn
#check Levels.Path.above_le
#check Levels.Path.omitted_nn
#check Levels.Path.omitted_le
#check Levels.Path.extra_fill
#check Levels.Path.above_floor
#check Levels.Path.omitted_floor
#check Levels.Path.cut_joint
#check Levels.Path.entry_mul
#check Levels.Path.post_holds
#check Levels.Path.raised_bound
#check Levels.mem_perp
#check Levels.cyclic_val
#check Levels.val_kill
#check Levels.combine_zero
#check Levels.combine_onto
#check Levels.Path.height_zero
#check Levels.Path.height_push
#check Levels.Path.post_first
#check Levels.Path.pre_first
#check Levels.Path.post_rank
#check Levels.Path.forward_bound
#check Levels.Path.forward_self
#check Levels.Path.restart
#check Levels.Path.cdf_nil
#check Levels.Path.hit_before
#check Levels.Path.atom_lower
#check Levels.Path.deep_lower
#check Levels.Path.deep_pos
#check Levels.Path.tilt
#check Levels.Path.tilt_sum
#check Levels.Path.omit_sum
#check Levels.Path.first_hit
#check Levels.Path.W_tilt
#check Levels.Path.pre_pgf
#check Levels.Path.post_pgf
#check Levels.Path.pgf_formula
#check Levels.Path.high_cons
#check Levels.Path.highWord_eq
#check Levels.Path.highWord_fill
#check Levels.Path.chop
#check Levels.Path.cut_high
#check Levels.Path.up_size
#check Levels.Path.repeats
#check Levels.Path.stitch_back
#check Levels.Path.putBack_size
#check Levels.Digits.factor_tilt
#check Levels.Digits.weight_tilt
#check Levels.Digits.series_pgf
#check Levels.Digits.segment_pgf
#check Levels.Digits.geometric_sum
#check Levels.restrict_alt
#check Levels.restrict_primary
#check Levels.restrict_separates
#check Levels.combine_bijective
#check Levels.perp_smaller
#check Levels.Path.post_zero
#check Levels.Path.peel
#check Levels.Path.start_peel
#check Levels.Path.next_peel
#check Levels.Path.forward_nn
#check Levels.Path.forward_le
#check Levels.Path.propagation
#check Levels.Path.deep_step
#check Levels.Path.crude
#check Levels.Path.hold_step
#check Levels.decompose
#check Levels.Hyperbolic.paired
#check Levels.Twist.Good.paired
#check Levels.Path.gap
#check Levels.Path.Kpos
#check Levels.Path.budget_pos
#check Levels.Path.level
#check Levels.Path.level_step
#check Levels.Path.convolution
#check Levels.Path.over
#check Levels.Path.g_compare
#check Levels.Path.strong
#check Levels.Path.gain_lower
#check Levels.Path.gain_pos
#check Levels.Path.forward_ge
#check Levels.Path.forward_next
#check Levels.Path.gain_le
#check Levels.Path.first_high
#check Levels.Path.prefix_law
#check Levels.Path.tilted_prefix
#check Levels.Path.before_sum
#check Levels.axis_killed
#check Levels.axis_member
#check Levels.test_components
#check Levels.layer_slice
#check Levels.width_shift
#check Levels.residual_class
#check Levels.Path.rate
#check Levels.Path.ratio
#check Levels.Path.tail_constant
#check Levels.Path.missed_bound
#check Levels.Path.scaled_omission
#check Levels.Path.sum_error
#check Levels.Path.deep_estimate
#check Levels.Path.normalized_limit
#check Levels.Path.vanishing_ratio
#check Levels.Path.backward
#check Levels.Path.scaled_limit
#check Levels.Path.mass_division
#check Levels.Path.perturb
#check Levels.Path.low
#check Levels.Path.joint_estimate
#check Levels.Path.conditional_estimate
#check Levels.Hyperbolic.hidden
#check Levels.Hyperbolic.prescribe
#check Levels.Path.mixed_le
#check Levels.Path.mixed_start
#check Levels.Path.mixed_atom
#check Levels.Path.mixed_step
#check Levels.Path.mixed_ge
#check Levels.Path.increment
#check Levels.Path.gain_floor
#check Levels.Path.packed_bound
#check Levels.Path.overshoot_embeds
#check Levels.Path.dominated
#check Levels.Path.signed
#check Levels.Constants.Reciprocity.root
#check Levels.ConstantMaps.Exact.subtract
#check Levels.Path.rejoin
#check Levels.Path.view_eq
#check Levels.Path.index_up
#check Levels.Path.index_pad
#check Levels.Path.top_up
#check Levels.Path.view_fill
#check Levels.Path.view_above
#check Levels.ConstantMaps.Exact.lift
#check Levels.Site.Foundations.realizes
#check Levels.Site.Foundations.inputs
#check Levels.Site.Foundations.full
#check Levels.Twist.Base.good
#check Levels.Path.variation_le
#check Levels.Path.le_variation
#check Levels.Path.compare_complement
#check Levels.Path.joint_complement
#check Levels.Path.limit_complement
#check Levels.Path.distance_bound
#check Levels.Path.tv_upper
#check Levels.Path.tv_lower
#check Levels.Path.second_pos
#check Levels.Path.second_mul
#check Levels.Path.deficit_lower
#check Levels.Path.atom_err
#check Levels.Path.gain_estimate
#check Levels.Mass.deficit_ub
#check Levels.Mass.deficit_bound
#check Levels.Mass.single_deficit
#check Levels.Path.secondary_pos
#check Levels.Path.two_terms
#check Levels.Path.sharp_probability
#check Levels.Path.leading_scaled
#check Levels.Path.land_lower
#check Levels.Path.run_lower
#check Levels.Path.exit_lower
#check Levels.Path.later_exit
#check Levels.Path.size_zero
#check Levels.Path.zero_atom
#check Levels.Path.zero_pos
#check Levels.Path.bulk
#check Levels.Path.sharp_variation
#check Levels.Path.tv_all_lower
#check Levels.Path.tv_all_upper
#check Levels.frequency_same
#check Levels.frequency_nn
#check Levels.frequency_mono
#check Levels.frequency_pos
#check Levels.Batch.deep_nn
#check Levels.Batch.joint_nn
#check Levels.Batch.joint_le
#check Levels.Batch.exists_twist
#check Levels.Path.both_le
#check Levels.Path.both_complement
#check Levels.Path.independent_complement
#check Levels.Path.view_inverse
#check Levels.Path.both_dominated
#check Levels.Path.profile_distance
#check Levels.Path.full_upper
#check Levels.Batch.SequenceBound.nn
#check Levels.Batch.period
#check Levels.Batch.deep_eq
#check Levels.Batch.joint_eq
#check Levels.Batch.event_floor
#check Levels.Batch.report_error
#check Levels.Batch.joint_law
#check Levels.Batch.deep_transfer
#check Levels.Batch.excess_transfer
#check Levels.Path.left_atom
#check Levels.Path.left_cdf
#check Levels.Path.left_limit
#check Levels.Path.full_lower
#check Levels.Path.sharp_profile
#check Levels.Path.profile_upper
#check Levels.Path.restore_output
#check Levels.Path.joint_independence
#check Levels.Path.ideal_rank
#check Levels.Mass.map_prob
#check Levels.Mass.uniform_prob
#check Levels.Mass.l1
#check Levels.delay_iff
#check Levels.Batch.delay_event
#check Levels.Path.run_tail
#check Levels.Path.run_atom
#check Levels.Batch.probability
#check Levels.Batch.next_term
#check Levels.Batch.low_order
#check Levels.Batch.positive
#check Levels.Batch.conditional_transfer
#check Levels.Batch.conditional
#check Levels.Batch.period_probability
#check Levels.Path.seen_zero
#check Levels.Path.rank_cast
#check Levels.Path.next_prefix
#check Levels.Path.chain_prefix
#check Levels.Path.chain_limit
#check Levels.Path.raw_eq
#check Levels.Batch.compare_tv
#check Levels.Batch.difference
#check Levels.Batch.relative_difference
#check Levels.Batch.relative_probability
#check Levels.Batch.empirical_zero
#check Levels.Batch.chain_zero
#check Levels.Batch.Pointwise.events
#check Levels.Path.run_prob
#check Levels.Path.run_gain
#check Levels.Path.run_ge
#check Levels.Path.run_le
#check Levels.Family.seed_matches
#check Levels.Family.trivial_eligible
#check Levels.Family.ramified_unique
#check Levels.Family.Arithmetic.on_sample
#check Levels.Family.Smith.parity
#check Levels.Batch.recover
#check Levels.Batch.profile_transfer
#check Levels.Batch.profile_conditional
#check Levels.Batch.profile_compare
#check Levels.Batch.profile_upper_bound
#check Levels.Batch.output_upper_bound
#check Levels.Path.run_distance
#check Levels.Path.run_exact
#check Levels.Path.run_sharp
#check Levels.Family.full_sequence
#check Levels.Family.uniform
#check Levels.Family.uniform_two
#check Levels.Family.uniform_conditional
#check Levels.Family.uniform_low
#check Levels.Family.uniform_period
#check Levels.Family.eventually_positive
#check Levels.Family.relative_asymptotic
#check Levels.Family.probability_second
#check Levels.Family.conditional_sharp
#check Levels.Family.conditional_limit
#check Levels.Family.rare_witnesses
#check Levels.Family.conditional_geometric
#check Levels.first_at
#check Levels.Batch.shape_prob
#check Levels.Batch.shape_error
#check Levels.Batch.shape_exists
#check Levels.Family.uniform_profile
#check Levels.Family.uniform_report
#check Levels.Family.profile_sharp
#check Levels.Family.profile_limit
#check Levels.Batch.delay_transfer
#check Levels.Batch.delay_conditional
#check Levels.Batch.delay_compare
#check Levels.Family.shape_estimate
#check Levels.Family.prescribed
#check Levels.Family.shape_limit
#check Levels.Family.delay_sharp
#check Levels.Family.L1Estimate.events
#check Levels.Family.L1Estimate.joint
#check Levels.Family.L1Estimate.profile
#check Levels.Path.t_add
#check Levels.Path.split_A
#check Levels.Path.limit_one
#check Levels.Path.inf_mono
#check Levels.Path.A_first
#check Levels.Path.inf_first
#check Levels.Path.inf_tail
#check Levels.Path.inf_second
#check Levels.Path.chance_nonempty
#check Levels.Path.leadingWide_pos
#check Levels.Path.empty_gap
#check Levels.Path.g_above
#check Levels.Path.g_squeeze
#check Levels.Path.dInf_le
#check Levels.Path.aInf_lower
#check Levels.Path.entrance_below
#check Levels.Path.entrance_ratio
#check Levels.Path.A_remainder
#check Levels.Path.flat_criterion
#check Levels.Path.graph_test
#check Levels.Path.flat_residual
#check Levels.Path.flat_only
#check Levels.Path.flat_upper
#check Levels.Path.flat_lower
#check Levels.Path.flat_pos
#check Levels.Path.flat_defect
#check Levels.Path.flat_empty
#check Levels.Path.flat_nonempty
#check Levels.Path.renewal_rate
#check Levels.Path.wide_main
#check Levels.Path.pow_floor
#check Levels.Path.normalize_pow
#check Levels.Path.wide_floor
#check Levels.Path.wide_model
#check Levels.Path.flat_push
#check Levels.Path.share_le
#check Levels.Path.graph_equal
#check Levels.Path.graph_gap
#check Levels.Path.renewal_complement
#check Levels.Path.negative_side
#check Levels.Path.renewal_bound
#check Levels.Path.renewal_exact
#check Levels.Path.renewal_expansion
#check Levels.Path.bits_zero
#check Levels.Path.shape_zero
#check Levels.Path.record_zero
#check Levels.Path.marginal_upper
#check Levels.Path.marginal_lower
#check Levels.Path.marginal_expansion
#check Levels.Batch.residual_transfer
#check Levels.Batch.ordinary_transfer
#check Levels.Batch.renewal_transfer
#check Levels.Batch.compare_both
#check Levels.Batch.compare_projected
#check Levels.Batch.transfer_cost
#check Levels.Batch.width_probability
#check Levels.Batch.width_positive
#check Levels.Batch.residual_estimate
#check Levels.choose_square
#check Levels.wide_exponent
#check Levels.WideWindow.horizon
#check Levels.WideWindow.vanishes
#check Levels.WideWindow.error
#check Levels.WideWindow.negligible
#check Levels.Family.wide_limit
#check Levels.Family.wide_positive
#check Levels.Family.wide_probability
#check Levels.Family.residual_ratio
#check Levels.Family.residual_convergence
#check Levels.Article.eligible_iff
#check Levels.Article.detection
#check Levels.Article.trajectory_image
#check Levels.Article.period_table
#check Levels.Article.residual_group
#check Levels.Article.arithmetic
#check Levels.Article.comparison
#check Levels.Article.joint
#check Levels.Article.rare
#check Levels.Article.orders
#check Levels.Article.sharp
#check Levels.Article.wide
#check Levels.Article.remaining

#print axioms Levels.bitPair
#print axioms Levels.bitSame
#print axioms Levels.Alt.flip
#print axioms Levels.binaryModulePair
#print axioms Levels.Mat.xpos
#print axioms Levels.Mat.xlt
#print axioms Levels.Mat.Qpos
#print axioms Levels.Mat.Qlt
#print axioms Levels.Mat.x2
#print axioms Levels.Mat.xpow
#print axioms Levels.Mat.xpow_le
#print axioms Levels.Mat.xpow_lt
#print axioms Levels.Mat.Qpow
#print axioms Levels.Mat.Qpow_le
#print axioms Levels.Mat.Qpow_lt
#print axioms Levels.Mat.xpow_two
#print axioms Levels.Mat.qpos
#print axioms Levels.Mat.qle
#print axioms Levels.Mat.qzero
#print axioms Levels.Mat.qone
#print axioms Levels.Mat.tpos
#print axioms Levels.Mat.tlt
#print axioms Levels.Mat.qstep
#print axioms Levels.Mat.qnext
#print axioms Levels.Mat.tnext
#print axioms Levels.Mat.q_ratio
#print axioms Levels.Mat.qlt
#print axioms Levels.Mat.margin
#print axioms Levels.mem_mult
#print axioms Levels.residue_dvd
#print axioms Levels.residue_dvd_int
#print axioms Levels.order_one
#print axioms Levels.residue_one
#print axioms Levels.residue_order_pos
#print axioms Levels.layer_zero
#print axioms Levels.layer_anti
#print axioms Levels.unit_order
#print axioms Levels.value_span
#print axioms Levels.eval_annihilator
#print axioms Levels.unit_zero_iff
#print axioms Levels.Roots.zeroSum
#print axioms Levels.Roots.dim_aug
#print axioms Levels.Roots.oddMany
#print axioms Levels.Roots.proj_point
#print axioms Levels.Roots.atom_apply
#print axioms Levels.Roots.expand
#print axioms Levels.finite_character
#print axioms Levels.pay_yes
#print axioms Levels.pay_no
#print axioms Levels.pay_zero
#print axioms Levels.pay_nonneg
#print axioms Levels.pay_le
#print axioms Levels.Mass.summable
#print axioms Levels.Mass.nn_prob
#print axioms Levels.Mass.le_one
#print axioms Levels.Mass.congr
#print axioms Levels.Mass.mono
#print axioms Levels.Mass.split
#print axioms Levels.Mass.point
#print axioms Levels.Mass.all
#print axioms Levels.Mass.none
#print axioms Levels.Mat.gzero
#print axioms Levels.Mat.Dzero
#print axioms Levels.Mat.Azero
#print axioms Levels.Mat.gstep
#print axioms Levels.Mat.Dstep
#print axioms Levels.Mat.Astep
#print axioms Levels.Mat.Astart
#print axioms Levels.Mat.gpos
#print axioms Levels.Mat.Dpos
#print axioms Levels.Mat.ganti
#print axioms Levels.Mat.Danti
#print axioms Levels.Mat.gle
#print axioms Levels.Mat.Dle
#print axioms Levels.Mat.Apos
#print axioms Levels.Mat.Aanti
#print axioms Levels.Mat.glower_tail
#print axioms Levels.Mat.glower
#print axioms Levels.two_rows
#print axioms Levels.scale_top
#print axioms Levels.eta_pos
#print axioms Levels.eta_zero
#print axioms Levels.Window.ratio
#print axioms Levels.Window.error
#print axioms Levels.Mat.entry_pos
#print axioms Levels.Mat.diag
#print axioms Levels.Mat.origin_step
#print axioms Levels.Mat.entry_step
#print axioms Levels.Mat.frames_pos
#print axioms Levels.Mat.frames_factor
#print axioms Levels.Mat.frames_ratio
#print axioms Levels.Mat.Admissible.lt
#print axioms Levels.Mat.Admissible.shift
#print axioms Levels.Mat.Admissible.tilt
#print axioms Levels.Mat.tvalid
#print axioms Levels.Mat.le_D
#print axioms Levels.Mat.le_A
#print axioms Levels.Mat.glimit
#print axioms Levels.Mat.Dlimit
#print axioms Levels.Mat.Alimit
#print axioms Levels.Mat.gInf_lower
#print axioms Levels.Mat.gInf_pos
#print axioms Levels.Mat.dInf_pos
#print axioms Levels.Mat.aInf_pos
#print axioms Levels.Mat.aInf_le
#print axioms Levels.Mat.grow
#print axioms Levels.prod_sum
#print axioms Levels.Mass.rectangle
#print axioms Levels.Mass.left
#print axioms Levels.Mass.right
#print axioms Levels.Mass.sum_of_fibers
#print axioms Levels.Roots.move_apply
#print axioms Levels.Roots.move_project
#print axioms Levels.Roots.move_atom
#print axioms Levels.Roots.swap_expand
#print axioms Levels.Roots.weil_alt
#print axioms Levels.Roots.weil_atom
#print axioms Levels.Roots.weil_injective
#print axioms Levels.Roots.rank_weil
#print axioms Levels.Roots.atom_pair
#print axioms Levels.pay_ne
#print axioms Levels.Mass.push
#print axioms Levels.Mass.tail
#print axioms Levels.Mass.tail_all
#print axioms Levels.Mass.total_split
#print axioms Levels.Mass.sum_small
#print axioms Levels.Mass.cdf
#print axioms Levels.Mass.cdf_add
#print axioms Levels.Mat.gaussian_zero
#print axioms Levels.Mat.gaussian_self
#print axioms Levels.Mat.block_zero
#print axioms Levels.Mat.term_zero
#print axioms Levels.Mat.term_out
#print axioms Levels.Mat.gaussian_nn
#print axioms Levels.Mat.block_nn
#print axioms Levels.Mat.term_nn
#print axioms Levels.Mat.gaussian_step
#print axioms Levels.Mat.grass_product
#print axioms Levels.Mat.grass_ge
#print axioms Levels.Mat.ratio_bound
#print axioms Levels.Mat.grass_le
#print axioms Levels.Mat.q_add
#print axioms Levels.Roots.change_usage
#print axioms Levels.Roots.swap_rank
#print axioms Levels.Roots.swap_fix
#print axioms Levels.Mass.score_zero
#print axioms Levels.Mass.score_sum
#print axioms Levels.Mass.pgf_sum
#print axioms Levels.Mass.score_nn
#print axioms Levels.Mass.score_le
#print axioms Levels.Mass.score_step
#print axioms Levels.Mass.product_pgf
#print axioms Levels.Mass.embed
#print axioms Levels.Roots.same_row
#print axioms Levels.Roots.off_diagonal
#print axioms Levels.Roots.ext_atom
#print axioms Levels.Roots.invariant_zero
#print axioms Levels.Mat.block_succ
#print axioms Levels.Mat.block_shift
#print axioms Levels.Mat.term_step
#print axioms Levels.Mat.series_step
#print axioms Levels.Mat.partition_identity
#print axioms Levels.Mass.coeff_le
#print axioms Levels.Mass.coefficients
#print axioms Levels.Mass.pgf_law
#print axioms Levels.Roots.gap_zero
#print axioms Levels.Roots.no_invariants
#print axioms Levels.Roots.pair_in
#print axioms Levels.Roots.irreducible
#print axioms Levels.Transport.mul_nat
#print axioms Levels.Transport.fixed
#print axioms Levels.fixed_doubling
#print axioms Levels.Path.height_nil
#print axioms Levels.Path.height_cons
#print axioms Levels.Path.index_zero
#print axioms Levels.Path.index_nil
#print axioms Levels.Path.index_succ
#print axioms Levels.Path.size_nil
#print axioms Levels.Path.size_cons
#print axioms Levels.Path.size_append
#print axioms Levels.Path.length_le_size
#print axioms Levels.Path.index_pos
#print axioms Levels.Path.W_empty
#print axioms Levels.Path.W_head
#print axioms Levels.Path.gate_nn
#print axioms Levels.Path.Wnn
#print axioms Levels.Path.cond_nn
#print axioms Levels.Path.base_nn
#print axioms Levels.Path.base_nil
#print axioms Levels.Path.cond_nil
#print axioms Levels.Path.state_zero
#print axioms Levels.Path.state_out
#print axioms Levels.Path.state_nn
#print axioms Levels.Geometry.Exact.no_two
#print axioms Levels.Geometry.Exact.vanishing
#print axioms Levels.Path.sum_heads
#print axioms Levels.Roots.universal_zero
#print axioms Levels.Path.cond_cons
#print axioms Levels.Path.state_sum
#print axioms Levels.Path.normalized_state_sum
#print axioms Levels.Path.state_self_lt
#print axioms Levels.Path.cond_out
#print axioms Levels.Roots.pair_fixed
#print axioms Levels.Roots.equivariant_trivial
#print axioms Levels.Roots.favored
#print axioms Levels.Site.mem_bracket
#print axioms Levels.Path.trunc_nn
#print axioms Levels.Path.trunc_step
#print axioms Levels.Path.trunc_bounded
#print axioms Levels.Path.cond_summable
#print axioms Levels.Roots.label_onto
#print axioms Levels.Roots.label_apply
#print axioms Levels.Roots.fibers
#print axioms Levels.Roots.fixed_card
#print axioms Levels.Site.Picard.all_edges
#print axioms Levels.Site.Picard.bracket_albanese
#print axioms Levels.Site.Picard.vanish_local
#print axioms Levels.Site.Picard.lift
#print axioms Levels.Path.suffix_eq
#print axioms Levels.Path.suffix_total
#print axioms Levels.Path.suffix_sum
#print axioms Levels.Site.annihilated
#print axioms Levels.Site.image
#print axioms Levels.Site.image_exact
#print axioms Levels.Site.full_test
#print axioms Levels.Path.gate_limit
#print axioms Levels.Path.gate_bound
#print axioms Levels.Path.prefix_limit
#print axioms Levels.Path.prefix_bounded
#print axioms Levels.Path.base_summable
#print axioms Levels.Path.prefix_lb
#print axioms Levels.Path.base_total
#print axioms Levels.Path.base_sum
#print axioms Levels.Primary.bound
#print axioms Levels.Primary.last
#print axioms Levels.Site.first_failure
#print axioms Levels.mem_slice
#print axioms Levels.cardBit
#print axioms Levels.card_slice
#print axioms Levels.independent_iff
#print axioms Levels.width_anti
#print axioms Levels.layer_step
#print axioms Levels.step_onto
#print axioms Levels.number_congr
#print axioms Levels.number_all
#print axioms Levels.number_part
#print axioms Levels.number_diff
#print axioms Levels.number_single
#print axioms Levels.number_pos
#print axioms Levels.Roots.mem_fixed
#print axioms Levels.Roots.cycle_count
#print axioms Levels.Roots.fixed_sign
#print axioms Levels.traj_even
#print axioms Levels.trajectory_step
#print axioms Levels.trace_lift
#print axioms Levels.trace_zero
#print axioms Levels.countAt_eq
#print axioms Levels.countAt_zero
#print axioms Levels.countAt_split
#print axioms Levels.double_count
#print axioms Levels.Mat.space_dim
#print axioms Levels.Mat.row_dim
#print axioms Levels.Mat.balance
#print axioms Levels.Mat.nullity_le
#print axioms Levels.Mat.range_eq
#print axioms Levels.Mat.exists_one
#print axioms Levels.Mat.count_rows
#print axioms Levels.Mat.count_rad
#print axioms Levels.Mat.count_forms_pos
#print axioms Levels.Mat.head_join
#print axioms Levels.Mat.rest_join
#print axioms Levels.Mat.join_parts
#print axioms Levels.Mat.parts
#print axioms Levels.Mat.border_apply
#print axioms Levels.Mat.border_pair
#print axioms Levels.cutoff_spec
#print axioms Levels.width_eq_zero
#print axioms Levels.Primary.layer_trivial
#print axioms Levels.Primary.width_ends
#print axioms Levels.Primary.cut
#print axioms Levels.Primary.count_end
#print axioms Levels.Mat.peel
#print axioms Levels.Mat.rejoin
#print axioms Levels.Mat.forms_succ
#print axioms Levels.Mat.mem_border
#print axioms Levels.Mat.rad_self
#print axioms Levels.block_step
#print axioms Levels.killed_count
#print axioms Levels.period_succ
#print axioms Levels.exact_count
#print axioms Levels.trace_start
#print axioms Levels.trace_step
#print axioms Levels.trace_fiber
#print axioms Levels.trace_rec
#print axioms Levels.count_traces
#print axioms Levels.Digits.ends_cons
#print axioms Levels.Digits.ends_tail
#print axioms Levels.Digits.factor_step
#print axioms Levels.Digits.factor_extend
#print axioms Levels.Digits.weight_eq
#print axioms Levels.Digits.weight_step
#print axioms Levels.Digits.factor_nn
#print axioms Levels.Digits.size_eq
#print axioms Levels.Mat.head_zero
#print axioms Levels.Mat.down
#print axioms Levels.Primary.size
#print axioms Levels.Primary.log_size
#print axioms Levels.table_exact
#print axioms Levels.toBase_inj
#print axioms Levels.witness_iff
#print axioms Levels.Mat.up
#print axioms Levels.Digits.product_total
#print axioms Levels.Digits.box_sum
#print axioms Levels.Digits.to_space
#print axioms Levels.Digits.weight_sum
#print axioms Levels.Digits.controlled
#print axioms Levels.Mat.all_pairs
#print axioms Levels.Mat.good_count
#print axioms Levels.Mat.step_count
#print axioms Levels.highest_nonzero
#print axioms Levels.width_large
#print axioms Levels.paired_width
#print axioms Levels.table_pos
#print axioms Levels.period_shift
#print axioms Levels.width_floor
#print axioms Levels.witness_floor
#print axioms Levels.Digits.weight_nn
#print axioms Levels.Digits.exhaustion
#print axioms Levels.Digits.bounded
#print axioms Levels.Digits.infinite
#print axioms Levels.Mat.total_pos
#print axioms Levels.Mat.total_next
#print axioms Levels.Mat.law_nonneg
#print axioms Levels.Mat.good_prob
#print axioms Levels.Mat.bad_prob
#print axioms Levels.Mat.law_zero
#print axioms Levels.Mat.law_step
#print axioms Levels.Mat.out
#print axioms Levels.Mat.start
#print axioms Levels.Mat.holding
#print axioms Levels.Mat.kernel
#print axioms Levels.Mat.wrong_parity
#print axioms Levels.Mat.kernel_support
#print axioms Levels.Mat.forms_card
#print axioms Levels.Kummer.filtered_eq
#print axioms Levels.Kummer.slice_image
#print axioms Levels.Kummer.Exact.lift
#print axioms Levels.Kummer.Exact.in_layer
#print axioms Levels.Mat.sum_tally
#print axioms Levels.Mat.sum_law
#print axioms Levels.Mat.has_law
#print axioms Levels.Kummer.Exact.splitting
#print axioms Levels.Kummer.Exact.rank
#print axioms Levels.Kummer.Exact.rank_infty
#print axioms Levels.StableAt.stable_eq
#print axioms Levels.Twist.Good.stable
#print axioms Levels.Twist.Good.columns_eq
#print axioms Levels.Twist.Good.observe_eq
#print axioms Levels.Mat.exact_term
#print axioms Levels.Mat.grass_moment
#print axioms Levels.Mat.radical_bound
#print axioms Levels.Mat.point_bound
#print axioms Levels.card_cyclic_layer
#print axioms Levels.width_cyclic
#print axioms Levels.Mat.xvalid
#print axioms Levels.Mat.gsplit
#print axioms Levels.Mat.split_inf
#print axioms Levels.Mat.shift_inf
#print axioms Levels.Mat.t_formula
#print axioms Levels.Mat.infinite_factors
#print axioms Levels.Mat.entrance_split
#print axioms Levels.Mat.mainC_pos
#print axioms Levels.Mat.entrance_pos
#print axioms Levels.Mat.entry_limit
#print axioms Levels.pi_slice
#print axioms Levels.width_pi
#print axioms Levels.Digits.series_step
#print axioms Levels.Digits.segment_step
#print axioms Levels.Digits.transform
#print axioms Levels.Digits.cylinder_step
#print axioms Levels.Digits.series_independent
#print axioms Levels.Digits.segment_independent
#print axioms Levels.sum_drop
#print axioms Levels.shape_width
#print axioms Levels.shape_primary
#print axioms Levels.shape_traces
#print axioms Levels.Path.q_shift
#print axioms Levels.Path.block_add
#print axioms Levels.Path.parity_init
#print axioms Levels.Path.entrance_expr
#print axioms Levels.Path.transition
#print axioms Levels.Path.first_limit
#print axioms Levels.from_cyclic
#print axioms Levels.lift_one
#print axioms Levels.assemble_single
#print axioms Levels.lift_basis
#print axioms Levels.Path.after_nil
#print axioms Levels.Path.after_cons
#print axioms Levels.Path.after_eq
#print axioms Levels.Path.base_cons
#print axioms Levels.Path.smith_eq
#print axioms Levels.Path.after_normalized
#print axioms Levels.Path.smith_normalized
#print axioms Levels.Path.matrix_self
#print axioms Levels.descend_inj
#print axioms Levels.layer_basis
#print axioms Levels.all_rows
#print axioms Levels.Path.model_eq
#print axioms Levels.Path.pre_nil
#print axioms Levels.Path.post_nil
#print axioms Levels.Path.pre_cons
#print axioms Levels.Path.post_cons
#print axioms Levels.Path.sorted
#print axioms Levels.Path.pre_sorted
#print axioms Levels.Path.post_sorted
#print axioms Levels.Path.fill_nil
#print axioms Levels.Path.fill_cons
#print axioms Levels.Path.fill_step
#print axioms Levels.Path.fill_head
#print axioms Levels.Path.end_fill
#print axioms Levels.Path.index_fill
#print axioms Levels.Path.next_fill
#print axioms Levels.Path.early_fill
#print axioms Levels.Path.first_fill
#print axioms Levels.Path.Hit.unique
#print axioms Levels.Path.word_end
#print axioms Levels.Path.stable_word
#print axioms Levels.Path.columns_word
#print axioms Levels.Path.cutoff_word
#print axioms Levels.Path.index_sum
#print axioms Levels.Path.order_word
#print axioms Levels.Path.width_word
#print axioms Levels.Path.width_deep
#print axioms Levels.Path.order_lower
#print axioms Levels.Path.model_multiplicity
#print axioms Levels.down_one
#print axioms Levels.layers_onto
#print axioms Levels.Primary.reconstruct
#print axioms Levels.Primary.iso_of_width
#print axioms Levels.Path.up_height
#print axioms Levels.Path.up_gate
#print axioms Levels.Path.block_eq
#print axioms Levels.Path.raise_factor
#print axioms Levels.Path.plateau_factor
#print axioms Levels.Path.fill_factor
#print axioms Levels.Path.sorted_tail
#print axioms Levels.Path.unfill
#print axioms Levels.Path.fill_unique
#print axioms Levels.Path.size_fill
#print axioms Levels.Path.seen_limit
#print axioms Levels.Path.prod_step
#print axioms Levels.Path.seen_step
#print axioms Levels.sum_total
#print axioms Levels.rigidity
#print axioms Levels.equiv_slice
#print axioms Levels.width_iso
#print axioms Levels.iso_criterion
#print axioms Levels.Path.D_mul
#print axioms Levels.Path.corner
#print axioms Levels.Path.up_nonempty
#print axioms Levels.Path.raise_ineq
#print axioms Levels.Path.atom_nn
#print axioms Levels.Path.deep_nn
#print axioms Levels.Path.deep_le
#print axioms Levels.Path.deep_series
#print axioms Levels.Path.deep_split
#print axioms Levels.Path.missed_nn
#print axioms Levels.Path.hit_split
#print axioms Levels.Path.cut
#print axioms Levels.Path.atom_eq
#print axioms Levels.Path.hit_eq
#print axioms Levels.Alternating.neg
#print axioms Levels.normalize_unit
#print axioms Levels.maximal_pair
#print axioms Levels.rectangle_primary
#print axioms Levels.rectangle_width
#print axioms Levels.rectangle_size
#print axioms Levels.rectangle_log
#print axioms Levels.floor_iff
#print axioms Levels.minimum_shape
#print axioms Levels.prod_slice
#print axioms Levels.width_sum
#print axioms Levels.Path.joint_nn
#print axioms Levels.Path.joint_le
#print axioms Levels.Path.joint_all
#print axioms Levels.Path.limit_nn
#print axioms Levels.Path.limit_le
#print axioms Levels.Path.limit_all
#print axioms Levels.Path.limit_even
#print axioms Levels.Path.above_nn
#print axioms Levels.Path.above_le
#print axioms Levels.Path.omitted_nn
#print axioms Levels.Path.omitted_le
#print axioms Levels.Path.extra_fill
#print axioms Levels.Path.above_floor
#print axioms Levels.Path.omitted_floor
#print axioms Levels.Path.cut_joint
#print axioms Levels.Path.entry_mul
#print axioms Levels.Path.post_holds
#print axioms Levels.Path.raised_bound
#print axioms Levels.mem_perp
#print axioms Levels.cyclic_val
#print axioms Levels.val_kill
#print axioms Levels.combine_zero
#print axioms Levels.combine_onto
#print axioms Levels.Path.height_zero
#print axioms Levels.Path.height_push
#print axioms Levels.Path.post_first
#print axioms Levels.Path.pre_first
#print axioms Levels.Path.post_rank
#print axioms Levels.Path.forward_bound
#print axioms Levels.Path.forward_self
#print axioms Levels.Path.restart
#print axioms Levels.Path.cdf_nil
#print axioms Levels.Path.hit_before
#print axioms Levels.Path.atom_lower
#print axioms Levels.Path.deep_lower
#print axioms Levels.Path.deep_pos
#print axioms Levels.Path.tilt
#print axioms Levels.Path.tilt_sum
#print axioms Levels.Path.omit_sum
#print axioms Levels.Path.first_hit
#print axioms Levels.Path.W_tilt
#print axioms Levels.Path.pre_pgf
#print axioms Levels.Path.post_pgf
#print axioms Levels.Path.pgf_formula
#print axioms Levels.Path.high_cons
#print axioms Levels.Path.highWord_eq
#print axioms Levels.Path.highWord_fill
#print axioms Levels.Path.chop
#print axioms Levels.Path.cut_high
#print axioms Levels.Path.up_size
#print axioms Levels.Path.repeats
#print axioms Levels.Path.stitch_back
#print axioms Levels.Path.putBack_size
#print axioms Levels.Digits.factor_tilt
#print axioms Levels.Digits.weight_tilt
#print axioms Levels.Digits.series_pgf
#print axioms Levels.Digits.segment_pgf
#print axioms Levels.Digits.geometric_sum
#print axioms Levels.restrict_alt
#print axioms Levels.restrict_primary
#print axioms Levels.restrict_separates
#print axioms Levels.combine_bijective
#print axioms Levels.perp_smaller
#print axioms Levels.Path.post_zero
#print axioms Levels.Path.peel
#print axioms Levels.Path.start_peel
#print axioms Levels.Path.next_peel
#print axioms Levels.Path.forward_nn
#print axioms Levels.Path.forward_le
#print axioms Levels.Path.propagation
#print axioms Levels.Path.deep_step
#print axioms Levels.Path.crude
#print axioms Levels.Path.hold_step
#print axioms Levels.decompose
#print axioms Levels.Hyperbolic.paired
#print axioms Levels.Twist.Good.paired
#print axioms Levels.Path.gap
#print axioms Levels.Path.Kpos
#print axioms Levels.Path.budget_pos
#print axioms Levels.Path.level
#print axioms Levels.Path.level_step
#print axioms Levels.Path.convolution
#print axioms Levels.Path.over
#print axioms Levels.Path.g_compare
#print axioms Levels.Path.strong
#print axioms Levels.Path.gain_lower
#print axioms Levels.Path.gain_pos
#print axioms Levels.Path.forward_ge
#print axioms Levels.Path.forward_next
#print axioms Levels.Path.gain_le
#print axioms Levels.Path.first_high
#print axioms Levels.Path.prefix_law
#print axioms Levels.Path.tilted_prefix
#print axioms Levels.Path.before_sum
#print axioms Levels.axis_killed
#print axioms Levels.axis_member
#print axioms Levels.test_components
#print axioms Levels.layer_slice
#print axioms Levels.width_shift
#print axioms Levels.residual_class
#print axioms Levels.Path.rate
#print axioms Levels.Path.ratio
#print axioms Levels.Path.tail_constant
#print axioms Levels.Path.missed_bound
#print axioms Levels.Path.scaled_omission
#print axioms Levels.Path.sum_error
#print axioms Levels.Path.deep_estimate
#print axioms Levels.Path.normalized_limit
#print axioms Levels.Path.vanishing_ratio
#print axioms Levels.Path.backward
#print axioms Levels.Path.scaled_limit
#print axioms Levels.Path.mass_division
#print axioms Levels.Path.perturb
#print axioms Levels.Path.low
#print axioms Levels.Path.joint_estimate
#print axioms Levels.Path.conditional_estimate
#print axioms Levels.Hyperbolic.hidden
#print axioms Levels.Hyperbolic.prescribe
#print axioms Levels.Path.mixed_le
#print axioms Levels.Path.mixed_start
#print axioms Levels.Path.mixed_atom
#print axioms Levels.Path.mixed_step
#print axioms Levels.Path.mixed_ge
#print axioms Levels.Path.increment
#print axioms Levels.Path.gain_floor
#print axioms Levels.Path.packed_bound
#print axioms Levels.Path.overshoot_embeds
#print axioms Levels.Path.dominated
#print axioms Levels.Path.signed
#print axioms Levels.Constants.Reciprocity.root
#print axioms Levels.ConstantMaps.Exact.subtract
#print axioms Levels.Path.rejoin
#print axioms Levels.Path.view_eq
#print axioms Levels.Path.index_up
#print axioms Levels.Path.index_pad
#print axioms Levels.Path.top_up
#print axioms Levels.Path.view_fill
#print axioms Levels.Path.view_above
#print axioms Levels.ConstantMaps.Exact.lift
#print axioms Levels.Site.Foundations.realizes
#print axioms Levels.Site.Foundations.inputs
#print axioms Levels.Site.Foundations.full
#print axioms Levels.Twist.Base.good
#print axioms Levels.Path.variation_le
#print axioms Levels.Path.le_variation
#print axioms Levels.Path.compare_complement
#print axioms Levels.Path.joint_complement
#print axioms Levels.Path.limit_complement
#print axioms Levels.Path.distance_bound
#print axioms Levels.Path.tv_upper
#print axioms Levels.Path.tv_lower
#print axioms Levels.Path.second_pos
#print axioms Levels.Path.second_mul
#print axioms Levels.Path.deficit_lower
#print axioms Levels.Path.atom_err
#print axioms Levels.Path.gain_estimate
#print axioms Levels.Mass.deficit_ub
#print axioms Levels.Mass.deficit_bound
#print axioms Levels.Mass.single_deficit
#print axioms Levels.Path.secondary_pos
#print axioms Levels.Path.two_terms
#print axioms Levels.Path.sharp_probability
#print axioms Levels.Path.leading_scaled
#print axioms Levels.Path.land_lower
#print axioms Levels.Path.run_lower
#print axioms Levels.Path.exit_lower
#print axioms Levels.Path.later_exit
#print axioms Levels.Path.size_zero
#print axioms Levels.Path.zero_atom
#print axioms Levels.Path.zero_pos
#print axioms Levels.Path.bulk
#print axioms Levels.Path.sharp_variation
#print axioms Levels.Path.tv_all_lower
#print axioms Levels.Path.tv_all_upper
#print axioms Levels.frequency_same
#print axioms Levels.frequency_nn
#print axioms Levels.frequency_mono
#print axioms Levels.frequency_pos
#print axioms Levels.Batch.deep_nn
#print axioms Levels.Batch.joint_nn
#print axioms Levels.Batch.joint_le
#print axioms Levels.Batch.exists_twist
#print axioms Levels.Path.both_le
#print axioms Levels.Path.both_complement
#print axioms Levels.Path.independent_complement
#print axioms Levels.Path.view_inverse
#print axioms Levels.Path.both_dominated
#print axioms Levels.Path.profile_distance
#print axioms Levels.Path.full_upper
#print axioms Levels.Batch.SequenceBound.nn
#print axioms Levels.Batch.period
#print axioms Levels.Batch.deep_eq
#print axioms Levels.Batch.joint_eq
#print axioms Levels.Batch.event_floor
#print axioms Levels.Batch.report_error
#print axioms Levels.Batch.joint_law
#print axioms Levels.Batch.deep_transfer
#print axioms Levels.Batch.excess_transfer
#print axioms Levels.Path.left_atom
#print axioms Levels.Path.left_cdf
#print axioms Levels.Path.left_limit
#print axioms Levels.Path.full_lower
#print axioms Levels.Path.sharp_profile
#print axioms Levels.Path.profile_upper
#print axioms Levels.Path.restore_output
#print axioms Levels.Path.joint_independence
#print axioms Levels.Path.ideal_rank
#print axioms Levels.Mass.map_prob
#print axioms Levels.Mass.uniform_prob
#print axioms Levels.Mass.l1
#print axioms Levels.delay_iff
#print axioms Levels.Batch.delay_event
#print axioms Levels.Path.run_tail
#print axioms Levels.Path.run_atom
#print axioms Levels.Batch.probability
#print axioms Levels.Batch.next_term
#print axioms Levels.Batch.low_order
#print axioms Levels.Batch.positive
#print axioms Levels.Batch.conditional_transfer
#print axioms Levels.Batch.conditional
#print axioms Levels.Batch.period_probability
#print axioms Levels.Path.seen_zero
#print axioms Levels.Path.rank_cast
#print axioms Levels.Path.next_prefix
#print axioms Levels.Path.chain_prefix
#print axioms Levels.Path.chain_limit
#print axioms Levels.Path.raw_eq
#print axioms Levels.Batch.compare_tv
#print axioms Levels.Batch.difference
#print axioms Levels.Batch.relative_difference
#print axioms Levels.Batch.relative_probability
#print axioms Levels.Batch.empirical_zero
#print axioms Levels.Batch.chain_zero
#print axioms Levels.Batch.Pointwise.events
#print axioms Levels.Path.run_prob
#print axioms Levels.Path.run_gain
#print axioms Levels.Path.run_ge
#print axioms Levels.Path.run_le
#print axioms Levels.Family.seed_matches
#print axioms Levels.Family.trivial_eligible
#print axioms Levels.Family.ramified_unique
#print axioms Levels.Family.Arithmetic.on_sample
#print axioms Levels.Family.Smith.parity
#print axioms Levels.Batch.recover
#print axioms Levels.Batch.profile_transfer
#print axioms Levels.Batch.profile_conditional
#print axioms Levels.Batch.profile_compare
#print axioms Levels.Batch.profile_upper_bound
#print axioms Levels.Batch.output_upper_bound
#print axioms Levels.Path.run_distance
#print axioms Levels.Path.run_exact
#print axioms Levels.Path.run_sharp
#print axioms Levels.Family.full_sequence
#print axioms Levels.Family.uniform
#print axioms Levels.Family.uniform_two
#print axioms Levels.Family.uniform_conditional
#print axioms Levels.Family.uniform_low
#print axioms Levels.Family.uniform_period
#print axioms Levels.Family.eventually_positive
#print axioms Levels.Family.relative_asymptotic
#print axioms Levels.Family.probability_second
#print axioms Levels.Family.conditional_sharp
#print axioms Levels.Family.conditional_limit
#print axioms Levels.Family.rare_witnesses
#print axioms Levels.Family.conditional_geometric
#print axioms Levels.first_at
#print axioms Levels.Batch.shape_prob
#print axioms Levels.Batch.shape_error
#print axioms Levels.Batch.shape_exists
#print axioms Levels.Family.uniform_profile
#print axioms Levels.Family.uniform_report
#print axioms Levels.Family.profile_sharp
#print axioms Levels.Family.profile_limit
#print axioms Levels.Batch.delay_transfer
#print axioms Levels.Batch.delay_conditional
#print axioms Levels.Batch.delay_compare
#print axioms Levels.Family.shape_estimate
#print axioms Levels.Family.prescribed
#print axioms Levels.Family.shape_limit
#print axioms Levels.Family.delay_sharp
#print axioms Levels.Family.L1Estimate.events
#print axioms Levels.Family.L1Estimate.joint
#print axioms Levels.Family.L1Estimate.profile
#print axioms Levels.Path.t_add
#print axioms Levels.Path.split_A
#print axioms Levels.Path.limit_one
#print axioms Levels.Path.inf_mono
#print axioms Levels.Path.A_first
#print axioms Levels.Path.inf_first
#print axioms Levels.Path.inf_tail
#print axioms Levels.Path.inf_second
#print axioms Levels.Path.chance_nonempty
#print axioms Levels.Path.leadingWide_pos
#print axioms Levels.Path.empty_gap
#print axioms Levels.Path.g_above
#print axioms Levels.Path.g_squeeze
#print axioms Levels.Path.dInf_le
#print axioms Levels.Path.aInf_lower
#print axioms Levels.Path.entrance_below
#print axioms Levels.Path.entrance_ratio
#print axioms Levels.Path.A_remainder
#print axioms Levels.Path.flat_criterion
#print axioms Levels.Path.graph_test
#print axioms Levels.Path.flat_residual
#print axioms Levels.Path.flat_only
#print axioms Levels.Path.flat_upper
#print axioms Levels.Path.flat_lower
#print axioms Levels.Path.flat_pos
#print axioms Levels.Path.flat_defect
#print axioms Levels.Path.flat_empty
#print axioms Levels.Path.flat_nonempty
#print axioms Levels.Path.renewal_rate
#print axioms Levels.Path.wide_main
#print axioms Levels.Path.pow_floor
#print axioms Levels.Path.normalize_pow
#print axioms Levels.Path.wide_floor
#print axioms Levels.Path.wide_model
#print axioms Levels.Path.flat_push
#print axioms Levels.Path.share_le
#print axioms Levels.Path.graph_equal
#print axioms Levels.Path.graph_gap
#print axioms Levels.Path.renewal_complement
#print axioms Levels.Path.negative_side
#print axioms Levels.Path.renewal_bound
#print axioms Levels.Path.renewal_exact
#print axioms Levels.Path.renewal_expansion
#print axioms Levels.Path.bits_zero
#print axioms Levels.Path.shape_zero
#print axioms Levels.Path.record_zero
#print axioms Levels.Path.marginal_upper
#print axioms Levels.Path.marginal_lower
#print axioms Levels.Path.marginal_expansion
#print axioms Levels.Batch.residual_transfer
#print axioms Levels.Batch.ordinary_transfer
#print axioms Levels.Batch.renewal_transfer
#print axioms Levels.Batch.compare_both
#print axioms Levels.Batch.compare_projected
#print axioms Levels.Batch.transfer_cost
#print axioms Levels.Batch.width_probability
#print axioms Levels.Batch.width_positive
#print axioms Levels.Batch.residual_estimate
#print axioms Levels.choose_square
#print axioms Levels.wide_exponent
#print axioms Levels.WideWindow.horizon
#print axioms Levels.WideWindow.vanishes
#print axioms Levels.WideWindow.error
#print axioms Levels.WideWindow.negligible
#print axioms Levels.Family.wide_limit
#print axioms Levels.Family.wide_positive
#print axioms Levels.Family.wide_probability
#print axioms Levels.Family.residual_ratio
#print axioms Levels.Family.residual_convergence
#print axioms Levels.Article.eligible_iff
#print axioms Levels.Article.detection
#print axioms Levels.Article.trajectory_image
#print axioms Levels.Article.period_table
#print axioms Levels.Article.residual_group
#print axioms Levels.Article.arithmetic
#print axioms Levels.Article.comparison
#print axioms Levels.Article.joint
#print axioms Levels.Article.rare
#print axioms Levels.Article.orders
#print axioms Levels.Article.sharp
#print axioms Levels.Article.wide
#print axioms Levels.Article.remaining
