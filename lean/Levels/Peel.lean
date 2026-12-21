import Levels.Restart

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def startRank (e j : ℕ) := if j%2=e then entrance j else 0

theorem post_zero (e : ℕ) (P : Word → Prop) :
    (post e 0).prob P = pay (P []) 1 := by
  have ht {w : Word} (hw : (post e 0).w w ≠ 0) : w = [] :=
    height_zero.mp (Nat.eq_zero_of_le_zero (post_sorted hw).2)
  by_cases hp : P []
  · rw [pay_yes hp,← (post e 0).all]
    exact (post e 0).congr fun _ h => iff_true_intro (by rwa [ht h])
  · rw [pay_no hp]
    exact (post e 0).none fun _ h => by rwa [ht h]

theorem peel (e : ℕ) (he : e ≤ 1) (μ : Mass Word) (κ : ℕ → ℝ)
    (h₀ : μ.w [] = κ e)
    (h₁ : ∀ i w, μ.w (i::w) = κ (e+2*(i+1)) * (post e (i+1)).w w)
    (hn : ∀ j, j%2 ≠ e → κ j = 0) (j : ℕ) (P : Word → Prop) :
    μ.prob (fun w => e+2*height w = j ∧ P w.tail) =
      κ j * (post e ((j-e)/2)).prob P := by
  by_cases hj : j%2=e
  · obtain ⟨i,rfl⟩ : ∃ i, j=e+2*i := ⟨(j-e)/2,by omega⟩
    rw [show (e+2*i-e)/2 = i by omega]
    cases i with
    | zero =>
      simp only [Nat.mul_zero,add_zero,post_zero]
      by_cases hp : P []
      · rw [pay_yes hp,mul_one,← h₀,← μ.point]
        apply μ.congr
        intro w _
        cases w <;> simp [hp]
      · rw [pay_no hp,mul_zero]
        apply μ.none
        intro w _
        cases w <;> simp [hp]
    | succ i =>
      have ht := height_push μ i (post e (i+1)) _ (h₁ i) (fun w => P w.tail)
      exact Eq.trans (μ.congr (fun _ _ => and_congr (by omega) Iff.rfl)) ht
  · rw [hn j hj,zero_mul]
    exact μ.none fun _ _ hx => by omega

theorem start_peel {e : ℕ} (he : e ≤ 1) (j : ℕ) (P : Word → Prop) :
    (pre e).prob (fun w => e+2*height w = j ∧ P w.tail) =
      startRank e j * (post e ((j-e)/2)).prob P := by
  apply peel e he
  · rw [pre_nil,startRank,if_pos (by omega),(parity_init he).2]
  · intro i w
    rw [startRank,if_pos (by omega),pre_cons he]
  · exact fun a ha => if_neg ha

theorem next_peel {e : ℕ} (he : e ≤ 1) (d j : ℕ) (P : Word → Prop) :
    (post e d).prob (fun w => e+2*height w = j ∧ P w.tail) =
      law (e+2*d) j * (post e ((j-e)/2)).prob P := by
  apply peel e he
  · exact (congrFun (after_eq he d) []).symm
  · exact post_cons he d
  · exact fun j hj => wrong_parity _ _ (by omega)

end Levels.Path
