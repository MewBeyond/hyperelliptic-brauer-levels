import Levels.Dominance

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

/-- Widths above and to the right of the required rectangle.
Both sequences keep the full dimensions. -/
structure Profile where
  rank : ℕ
  top : Trace
  side : Trace

def trim (h b : ℕ) (r : Report) : Profile :=
  ⟨r.rank,fun i => r.widths i - 2*h,fun j => min (2*h) (r.widths (b+1+j))⟩

def join (h b : ℕ) (p : Profile) (i : ℕ) :=
  p.top i + if i ≤ b then 2*h else p.side (i-(b+1))

theorem rejoin {h b : ℕ} {r : Report} (hm : Antitone r.widths)
    (hb : 2*h ≤ r.widths b) : join h b (trim h b r) = r.widths := by
  funext i
  simp only [join,trim]
  split
  · exact Nat.sub_add_cancel (hb.trans (hm (by assumption)))
  · rw [Nat.add_sub_of_le (by omega : b+1 ≤ i)]
    omega

def view (e h b : ℕ) (w : Word) := trim h b (report (encode e w))
def ideal (e : ℕ) (z : Word × Word) : Profile :=
  ⟨e,fun i => 2*index z.1 i,fun j => 2*index z.2 j⟩

theorem view_eq {e h b : ℕ} {p v w : Word}
    (hp : ∀ i, index w i - h = index p i)
    (hv : ∀ j, min h (index w (b+1+j)) = index v j) :
    view e h b w = ideal e (p,v) := by
  simp only [view,trim,ideal,report,stable_word,columns_word]
  congr 1
  · funext i
    have := hp i
    omega
  · funext j
    have := hv j
    omega

theorem index_up (h : ℕ) (p v : Word) (i : ℕ) :
    index (up h p ++ v) i =
    if i < p.length then h + index p i else index v (i-p.length) := by
  induction p generalizing i with
  | nil => simp [up]
  | cons j p ih =>
    change index ((j+h) :: (up h p ++ v)) i = _
    cases i with
    | zero => simp; omega
    | succ i => simp only [index_succ,ih,List.length_cons,Nat.succ_lt_succ_iff,
        Nat.succ_sub_succ_eq_sub]

theorem index_pad (k m : ℕ) (v : Word) (i : ℕ) :
    index (List.replicate m k ++ v) i =
      if i < m then k+1 else index v (i-m) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append]
    cases i with
    | zero => simp
    | succ i => simp only [index_succ,ih,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]

theorem top_up {h : ℕ} {v : Word} (hv : ∀ j, index v j ≤ h) (p : Word) (i : ℕ) :
    index (up h p ++ v) i - h = index p i := by
  rw [index_up]
  split
  · omega
  · have := index_pos p i
    have := hv (i-p.length)
    omega

theorem view_fill (e k b : ℕ) {p v : Word} (hp : p.length ≤ b)
    (hv : ∀ j, index v j ≤ k+1) :
    view e (k+1) b (fill k b p v) = ideal e (p,v) := by
  apply view_eq
  · unfold fill
    apply top_up
    intro j
    rw [index_pad]
    split
    · exact le_rfl
    · apply hv
  · intro j
    rw [next_fill k b hp v j,min_eq_right (hv j)]

theorem view_above (e k b : ℕ) {p v : Word} (hp : b < p.length)
    (hv : ∀ j, index v j ≤ k+1) :
    view e (k+1) b (up (k+1) p ++ v) = ideal e (putBack k b p v) := by
  apply view_eq (top_up hv p)
  intro j
  rw [index_up,index_pad]
  split
  · rw [if_pos (by omega)]
    omega
  · rw [if_neg (by omega),min_eq_right (hv _)]
    congr 1
    omega

end Levels.Path
