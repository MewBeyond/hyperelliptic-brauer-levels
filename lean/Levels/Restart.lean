import Levels.Cut
import Levels.RadicalBound

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def forward (e d h : ℕ) := (post e d).prob (fun v => h ≤ height v)

theorem height_zero {v : Word} : height v = 0 ↔ v = [] := by
  cases v <;> simp

theorem height_push (μ : Mass Word) (j : ℕ) (ν : Mass Word) (c : ℝ)
    (hw : ∀ v, μ.w (j::v) = c * ν.w v) (P : Word → Prop) :
    μ.prob (fun w => height w = j+1 ∧ P w) = c * ν.prob (fun v => P (j::v)) := by
  have ht := ν.push μ (fun _ => True) (fun w => height w = j+1) (j :: ·) c
    (fun _ _ _ _ h => (List.cons.inj h).2) (by
      rintro (_|⟨i,l⟩) _ hh
      · simp at hh
      · simp at hh
        exact ⟨l,trivial,by rw [hh]⟩)
    (fun v _ => ⟨rfl,hw v⟩) P
  simpa only [true_and] using ht

variable {e : ℕ} (he : e ≤ 1)
include he

theorem post_first (d j : ℕ) :
    (post e d).prob (fun v => height v = j) = law (e+2*d) (e+2*j) := by
  cases j with
  | zero =>
    simp only [height_zero,Mass.point,post_nil,Nat.mul_zero,Nat.add_zero]
    exact (congrFun (after_eq he d) []).trans (cond_nil _ _) |>.symm
  | succ j =>
    simpa only [and_true,Mass.all,mul_one] using
      height_push (post e d) j (post e (j+1)) _ (post_cons he d j) (fun _ => True)

theorem pre_first (h : ℕ) : atom e h 0 = entrance (e+2*h) := by
  simp only [atom,index_zero]
  cases h with
  | zero => simp only [height_zero,Mass.point,pre_nil,Nat.mul_zero,Nat.add_zero,
      (parity_init he).2]
  | succ j =>
    simpa only [and_true,Mass.all,mul_one] using
      height_push (pre e) j (post e (j+1)) _ (pre_cons he j) (fun _ => True)

theorem post_rank (d j : ℕ) :
    (post e d).prob (fun v => e+2*height v = j) = law (e+2*d) j := by
  by_cases hh : ∃ i, j = e+2*i
  · obtain ⟨i,rfl⟩ := hh
    rw [← post_first he d i]
    exact (post e d).congr fun _ _ => by omega
  · rw [(post e d).none (fun v _ h => hh ⟨height v,h.symm⟩)]
    symm
    by_contra hn
    obtain ⟨l,hl⟩ := kernel_support hn
    exact hh ⟨d-l,by omega⟩

theorem forward_bound (d h : ℕ) : forward e d h ≤ 4 * q (e+2*h) := by
  have hs := (post e d).tail_all (fun v => e + 2 * height v) (e+2*h)
  simp only [post_rank he,Nat.add_le_add_iff_left,
    Nat.mul_le_mul_left_iff (by decide : 0 < 2)] at hs
  unfold forward
  rw [← hs.tsum_eq]
  exact radical_bound _ _

theorem forward_self (h : ℕ) : forward e h h = q (e+2*h) := by
  rw [← holding,← post_first he h h]
  exact (post e h).congr fun w hw => by have := (post_sorted hw).2; omega

theorem restart {h : ℕ} (hh : 0 < h) (b : ℕ) (P : Word → Prop) :
    (pre e).prob (fun w => index w b = h ∧ P (w.drop (b+1))) =
      atom e h b * (post e h).prob P := by
  obtain _|k := h
  · omega
  rw [cut he,atom_eq he hh,pair,prefixCDF,mul_assoc (_ * _) ((pre _).prob _) _,← Mass.rectangle]
  congr 1
  apply Mass.congr
  rintro ⟨p,v⟩ _
  by_cases hp : p.length ≤ b
  · rw [← List.drop_drop,end_fill k b hp]
    simp
  · simp [hp]

end Levels.Path
