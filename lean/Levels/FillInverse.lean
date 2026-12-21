import Levels.Arrival

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem sorted_tail {i : ℕ} {w : Word} (hm : Antitone (index (i :: w))) :
    Antitone (index w) := by
  intro a b hab
  simpa only [index_succ] using hm (Nat.succ_le_succ hab)

/-- Chop off the first column. A letter larger than k belongs to the prefix. -/
theorem unfill {k b : ℕ} {w : Word} (hm : Antitone (index w))
    (hb : index w b = k+1) :
    ∃ p v : Word, p.length ≤ b ∧ fill k b p v = w := by
  induction b generalizing w with
  | zero =>
    cases w with
    | nil => simp at hb
    | cons i v =>
      simp at hb
      subst i
      exact ⟨[],v,le_rfl,rfl⟩
  | succ b ih =>
    cases w with
    | nil => simp at hb
    | cons i w =>
      obtain ⟨p,v,hp,rfl⟩ := ih (sorted_tail hm) (by simpa using hb)
      have hs := hm (Nat.zero_le (b+1))
      rw [hb,index_zero,height_cons] at hs
      by_cases hi : k < i
      · refine ⟨(i-(k+1))::p,v,by simp only [List.length_cons]; omega,?_⟩
        rw [fill_cons,Nat.sub_add_cancel hi]
      have hi0 : i = k := by omega
      subst i
      obtain rfl : p = [] := by
        have ht := hm (show 0 ≤ 1 by decide)
        rw [index_succ,early_fill k b hp v (Nat.zero_le _)] at ht
        have hv := index_pos p 0
        simp only [index_zero,height_cons] at ht hv
        exact List.length_eq_zero_iff.mp (by omega)
      exact ⟨[],v,Nat.zero_le _,fill_step _ _ _⟩

theorem fill_unique {k b : ℕ} {p l v w : Word} (hp : p.length ≤ b) (hl : l.length ≤ b)
    (hf : fill k b p v = fill k b l w) : p = l ∧ v = w := by
  have hx : p.length = l.length := by
    have ht := first_fill k b hp v
    rw [hf] at ht
    exact ht.unique (first_fill k b hl w)
  have hy := congrArg (List.drop b) hf
  rw [end_fill k b hp,end_fill k b hl,List.cons.injEq] at hy
  obtain rfl : v = w := hy.2
  rw [fill,fill,hx,List.append_cancel_right_eq] at hf
  have h : ∀ p : Word, (up (k+1) p).map (· - (k+1)) = p := by
    intro p
    simp [up,List.map_map,Function.comp_def]
  exact ⟨(h p).symm.trans (by rw [hf,h]),rfl⟩

theorem size_fill (k b : ℕ) {p : Word} (hp : p.length ≤ b) (v : Word) :
    size (fill k b p v) = (k+1)*(b+1)+size p+size v := by
  induction b generalizing p with
  | zero =>
    obtain rfl : p = [] := List.length_eq_zero_iff.mp (by omega)
    simp
  | succ b ih =>
    cases p with
    | nil =>
      rw [fill_step,size_cons,ih (by simp),Nat.mul_succ (k+1) (b+1)]
      omega
    | cons i p =>
      simp only [List.length_cons] at hp
      rw [fill_cons,size_cons,size_cons,ih (by omega),Nat.mul_succ (k+1) (b+1)]
      omega

end Levels.Path
