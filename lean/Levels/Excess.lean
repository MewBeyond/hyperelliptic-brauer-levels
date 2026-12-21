import Levels.Cut
import Levels.PathsReport

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def excess (h b : ℕ) (w : Word) := 2*size w - 2*h*(b+1)
def extra (z : Word × Word) := 2*(size z.1 + size z.2)
def joint (e h b : ℕ) (B : ℕ → Prop) :=
  (pre e).prob (fun w => h ≤ index w b ∧ B (excess h b w))
def above (e h b : ℕ) (B : ℕ → Prop) :=
  (pre e).prob (fun w => h+1 ≤ index w b ∧ B (excess h b w))
def limitLaw (e h : ℕ) (B : ℕ → Prop) := (pair e h).prob (fun z => B (extra z))
def omitted (e h b : ℕ) (B : ℕ → Prop) :=
  (pair e h).prob (fun z => b < z.1.length ∧ B (extra z))
def givenDeep (e h b : ℕ) (B : ℕ → Prop) := joint e h b B / deep e h b

theorem joint_nn (e h b : ℕ) (B : ℕ → Prop) : 0 ≤ joint e h b B := (pre _).nn_prob _
theorem joint_le (e h b : ℕ) (B : ℕ → Prop) : joint e h b B ≤ deep e h b :=
  (pre e).mono fun _ _ hp => hp.1
theorem joint_all (e h b : ℕ) : joint e h b (fun _ => True) = deep e h b := by
  simp only [joint,and_true,deep]
theorem limit_nn (e h : ℕ) (B : ℕ → Prop) : 0 ≤ limitLaw e h B := (pair _ _).nn_prob _
theorem limit_le (e h : ℕ) (B : ℕ → Prop) : limitLaw e h B ≤ 1 := (pair _ _).le_one _
theorem limit_all (e h : ℕ) : limitLaw e h (fun _ => True) = 1 := (pair _ _).all
theorem limit_even (e h : ℕ) : limitLaw e h Even = 1 := by
  rw [limitLaw,← (pair e h).all]
  exact (pair _ _).congr fun z _ => iff_true_intro ⟨_,two_mul _⟩

theorem above_nn (e h b : ℕ) (B : ℕ → Prop) : 0 ≤ above e h b B := (pre _).nn_prob _
theorem above_le (e h b : ℕ) (B : ℕ → Prop) : above e h b B ≤ deep e (h+1) b :=
  (pre e).mono fun _ _ hp => hp.1
theorem omitted_nn (e h b : ℕ) (B : ℕ → Prop) : 0 ≤ omitted e h b B :=
  (pair _ _).nn_prob _
theorem omitted_le (e h b : ℕ) (B : ℕ → Prop) :
    omitted e h b B ≤ (pre (e+2*h)).prob (fun p => b < p.length) := by
  rw [← Mass.left (pre (e+2*h)) (post e h) (fun p => b < p.length)]
  exact (pair e h).mono fun _ _ hp => hp.1

theorem extra_fill (k b : ℕ) {p : Word} (hp : p.length ≤ b) (v : Word) :
    excess (k+1) b (fill k b p v) = extra (p,v) := by
  rw [excess,size_fill k b hp v,extra, Nat.mul_assoc 2 (k+1)]
  dsimp
  omega

theorem above_floor {e h b : ℕ} {w : Word} (hw : (pre e).w w ≠ 0)
    (hi : h+1 ≤ index w b) : 2*(b+1) ≤ excess h b w := by
  have hx := order_lower hw hi
  rw [excess]
  rw [Nat.mul_add 2 h 1,add_mul] at hx
  omega

theorem omitted_floor {z : Word × Word} {b : ℕ} (hz : b < z.1.length) :
    2*(b+1) ≤ extra z := by
  rw [extra]
  have hp := length_le_size z.1
  omega

theorem cut_joint {e h : ℕ} (he : e ≤ 1) (hh : 0 < h) (b : ℕ) (B : ℕ → Prop) :
    joint e h b B = mainC (e+2*h) * q (e+2*h)^b *
      (limitLaw e h B - omitted e h b B) + above e h b B := by
  obtain _|k := h
  · omega
  rw [joint,(pre e).split _ (fun w => index w b = k+1)]
  congr 1
  · have h₁ := cut he k b (fun w => B (excess (k+1) b w))
    refine Eq.trans ((pre e).congr (F := fun w => index w b = k+1 ∧ B (excess (k+1) b w))
      (fun w _ => ⟨fun p => ⟨p.2,p.1.2⟩,fun p => ⟨⟨p.1.ge,p.2⟩,p.1⟩⟩)) ?_
    rw [h₁,limitLaw,(pair e (k+1)).split (fun z => B (extra z)) (fun z => z.1.length ≤ b)]
    have h₂ : (pair e (k+1)).prob
        (fun z => B (extra z) ∧ ¬ z.1.length ≤ b) = omitted e (k+1) b B :=
      (pair e (k+1)).congr fun _ _ => by simp only [not_le,and_comm]
    rw [h₂,add_sub_cancel_right]
    congr 1
    apply Mass.congr
    rintro ⟨p,v⟩ _
    by_cases hp : p.length ≤ b
    · simp only [hp,extra_fill k b hp,true_and,and_true]
    · simp [hp]
  · apply Mass.congr
    intro w _
    exact ⟨fun p => ⟨by omega,p.1.2⟩,fun p => ⟨⟨by omega,p.2⟩,by omega⟩⟩

end Levels.Path
