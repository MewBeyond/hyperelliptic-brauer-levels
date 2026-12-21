import Levels.CutWords
import Levels.Tilt

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem first_high {k : ℕ} (i : ℕ) (p v : Word) (hp : p.length ≤ i) :
    Hit k i (fill k i p v) ↔ p.length = i := by
  have ht := first_fill k i hp v
  exact ⟨fun hx => ht.unique hx,fun h => by simpa only [h] using ht⟩

theorem prefix_law {e h : ℕ} (he : e ≤ 1) (hh : 0 < h) (i : ℕ) (P : Word → Prop) :
    (pre e).prob (fun w => Hit (h-1) i w ∧ P (highWord h w)) / q (e+2*h)^i =
      mainC (e+2*h) * (pre (e+2*h)).prob (fun p => p.length = i ∧ P p) := by
  obtain _|k := h
  · omega
  have ht := cut he k i (fun w => Hit k i w ∧ P (highWord (k+1) w))
  rw [div_eq_iff (pow_pos (qpos _) _).ne',mul_right_comm (mainC _)]
  refine Eq.trans ((pre e).congr (F := fun w =>
    index w i = k+1 ∧ Hit k i w ∧ P (highWord (k+1) w))
    (fun _ _ => ⟨fun p => ⟨p.1.1,p⟩,And.right⟩)) ?_
  rw [ht,pair,← Mass.left (pre (e+2*(k+1))) (post e (k+1)) (fun p => p.length = i ∧ P p)]
  congr 1
  apply Mass.congr
  rintro ⟨p,v⟩ _
  rw [highWord_fill]
  constructor
  · rintro ⟨hp,hx,hp'⟩
    exact ⟨(first_high _ _ _ hp).mp hx,hp'⟩
  · rintro ⟨hp,hp'⟩
    exact ⟨hp.le,(first_high _ _ _ hp.le).mpr hp,hp'⟩

theorem tilted_prefix {e h : ℕ} (he : e ≤ 1) (hh : 0 < h) (P : Word → Prop) :
    HasSum (fun i =>
      (pre e).prob (fun w => Hit (h-1) i w ∧ P (highWord h w)) / q (e+2*h)^i)
      (mainC (e+2*h) * (pre (e+2*h)).prob P) := by
  simp only [prefix_law he hh]
  have hs := (pre (e+2*h)).sum_of_fibers List.length P
  simpa only [and_comm] using hs.mul_left (mainC (e+2*h))

theorem before_sum {k i : ℕ} {w : Word} (hm : Antitone (index w)) (hi : Hit k i w) :
    ∑ j ∈ range i, (index w j - (k+1)) = size (highWord (k+1) w) := by
  obtain ⟨p,v,hp,rfl⟩ := unfill hm hi.1
  rw [highWord_fill,← index_sum]
  have he := (first_high i p v hp).mp hi
  refine sum_congr (by rw [he]) ?_
  intro j hj
  rw [early_fill k i hp v (mem_range.mp hj).le,Nat.add_sub_cancel_left]

end Levels.Path
