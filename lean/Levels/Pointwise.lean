import Levels.RawChain

noncomputable section

open Finset

namespace Levels.Batch

open Mat Path Filter Topology

/-- Count one character for each index. The comparison is pointwise on
nonincreasing traces and summed in absolute value as in Theorem 2.14. -/
structure Pointwise {g : ℕ} (S : Batch g) (e : ℕ) (δ : ℝ) : Prop where
  finite : Finite S.I
  populated : Nonempty S.I
  parity : e ≤ 1
  fixed : ∀ i, (S.twist i).K.ranks 0 % 2 = e
  estimate : ∃ v ≤ δ, HasSum (fun r : {r : Trace // Antitone r} =>
    |frequency (fun i => (S.twist i).K.ranks = r.val) - raw e r.val|) v

theorem empirical_zero {g : ℕ} {S : Batch g} [Finite S.I] [Nonempty S.I] (ha : S.Arithmetic)
    {r : Trace} (hr : ¬Antitone r) :
    frequency (fun i => (S.twist i).K.ranks = r) = 0 := by
  by_contra h
  obtain ⟨i,rfl⟩ := frequency_pos.mp
    (lt_of_le_of_ne (frequency_nn _) (Ne.symm h))
  haveI := ((ha i).marked 0).finite
  apply hr
  intro a b hab
  rw [(ha i).kummer.rank,(ha i).kummer.rank]
  exact Nat.add_le_add_left (width_anti a b hab) _

theorem chain_zero {e : ℕ} (he : e ≤ 1) {r : Trace} (hr : ¬Antitone r) :
    raw e r = 0 := by
  rw [raw_eq he,model_eq]
  apply (pre e).none (E := fun w => encode e w = r)
  rintro w hw rfl
  exact hr (fun _ _ hij => Nat.add_le_add_left (Nat.mul_le_mul_left _ (pre_sorted hw hij)) _)

theorem Pointwise.events {g e : ℕ} {S : Batch g} {δ : ℝ}
    (hp : S.Pointwise e δ) (ha : S.Arithmetic) : S.SequenceBound e (δ/2) := by
  haveI := hp.finite
  haveI := hp.populated
  refine ⟨hp.finite,hp.populated,hp.parity,hp.fixed,?_⟩
  let μ := (Mass.uniform S.I).map (fun i => (S.twist i).K.ranks)
  let ν := (model e hp.parity).map (encode e)
  obtain ⟨v,hv,h⟩ := hp.estimate
  have he (r : Trace) : |μ.w r - ν.w r| =
      |frequency (fun i => (S.twist i).K.ranks = r) - raw e r| := by
    rw [raw_eq hp.parity,← Mass.uniform_prob]; rfl
  have ht : HasSum (fun r => |μ.w r - ν.w r|) v := by
    simp only [he]
    refine (Function.Injective.hasSum_iff
      (Subtype.val_injective (p := fun r : Trace => Antitone r)) ?_).mp h
    intro r hr
    have hn : ¬Antitone r := fun hm => hr ⟨⟨r,hm⟩,rfl⟩
    rw [empirical_zero ha hn,chain_zero hp.parity hn,sub_self,abs_zero]
  intro P
  have hu := (μ.l1 ht P).trans (div_le_div_of_nonneg_right hv zero_lt_two.le)
  unfold μ ν at hu
  rw [Mass.map_prob,Mass.map_prob,Mass.uniform_prob] at hu
  exact hu

end Levels.Batch
