import Levels.Excess

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

/-- Read the initial string of parts strictly above h, subtracting h. -/
def highWord (h : ℕ) : Word → Word :=
  List.rec (motive := fun _ => Word) [] (fun i _ prev => if h ≤ i then (i-h)::prev else [])

theorem high_cons (h i : ℕ) (w : Word) :
    highWord h (i::w) = if h ≤ i then (i-h) :: highWord h w else [] := rfl

theorem highWord_eq (h : ℕ) (p v : Word) (hv : height v ≤ h) :
    highWord h (up h p ++ v) = p := by
  induction p with
  | nil =>
    change highWord h v = []
    cases v with
    | nil => rfl
    | cons i v =>
      rw [height_cons] at hv
      rw [high_cons,if_neg (by omega)]
  | cons i p ih =>
    change highWord h ((i+h)::(up h p ++ v)) = _
    rw [high_cons, if_pos (by omega), Nat.add_sub_cancel, ih]

theorem highWord_fill (k b : ℕ) (p v : Word) :
    highWord (k+1) (fill k b p v) = p := by
  unfold fill
  exact highWord_eq _ p _ (by rw [List.replicate_succ,List.cons_append,height_cons])

theorem chop (h : ℕ) (w : Word) :
    ∃ v : Word, height v ≤ h ∧ up h (highWord h w) ++ v = w := by
  induction w with
  | nil => exact ⟨[],Nat.zero_le _,rfl⟩
  | cons i w ih =>
    rw [high_cons]
    by_cases hi : h ≤ i
    · obtain ⟨v,hv,he⟩ := ih
      rw [if_pos hi]
      refine ⟨v,hv,?_⟩
      change (i-h+h) :: (up h (highWord h w) ++ v) = _
      rw [Nat.sub_add_cancel hi,he]
    · rw [if_neg hi]
      exact ⟨i::w,by rw [height_cons]; omega,rfl⟩

theorem cut_high {h b : ℕ} {w : Word} (hm : Antitone (index w))
    (hw : h+1 ≤ index w b) : b < (highWord h w).length := by
  obtain ⟨v,hv,he⟩ := chop h w
  by_contra! hb
  have ht := hw.trans (hm hb)
  have hs (p : Word) : index (up h p ++ v) p.length = height v := by
    have hl : (up h p).length = p.length := by simp [up]
    rw [index,← hl,List.drop_left]
  have hi := hs (highWord h w)
  rw [he] at hi
  omega

theorem up_size (h : ℕ) (p : Word) : size (up h p) = h*p.length + size p := by
  induction p with
  | nil => simp [up]
  | cons i p ih =>
    change size ((i+h)::up h p) = _
    rw [size_cons,ih,size_cons,List.length_cons,Nat.mul_succ]
    omega

theorem repeats (k j : ℕ) : size (List.replicate j k) = (k+1)*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,size_cons,ih,Nat.mul_succ]
    omega

def restitch (h b : ℕ) (z : Word × Word) :=
  up h z.1 ++ z.2.drop (z.1.length-(b+1))

def putBack (k b : ℕ) (p v : Word) : Word × Word :=
  (p,List.replicate (p.length-(b+1)) k ++ v)

theorem stitch_back (k b : ℕ) (p v : Word) :
    restitch (k+1) b (putBack k b p v) = up (k+1) p ++ v := by
  simp [restitch,putBack]

theorem putBack_size (k b : ℕ) {p : Word} (hp : b < p.length) (v : Word) :
    extra (putBack k b p v) = excess (k+1) b (up (k+1) p ++ v) := by
  simp only [extra,putBack,size_append,repeats,excess,up_size,Nat.mul_assoc 2 (k+1)]
  have he : (k+1)*p.length = (k+1)*(b+1) + (k+1)*(p.length-(b+1)) := by
    rw [← Nat.mul_add,Nat.add_sub_of_le hp]
  omega

end Levels.Path
