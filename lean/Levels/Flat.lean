import Levels.EmptyMass

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem flat_criterion {b k : ℕ} {w : Word} (hm : Antitone (index w))
    (hb : k+1 ≤ index w b) :
    (k+1)*(b+1) + size (w.drop (b+1)) ≤ size w ∧
    (size w = (k+1)*(b+1) + size (w.drop (b+1)) →
      fill k b [] (w.drop (b+1)) = w) := by
  induction b generalizing w with
  | zero =>
    cases w with
    | nil => simp at hb
    | cons i v =>
      simp only [index_zero,height_cons] at hb
      rw [size_cons,zero_add,mul_one,List.drop_succ_cons,List.drop_zero]
      constructor
      · omega
      · intro he
        rw [fill_nil,List.replicate_one,List.singleton_append]
        congr 1; omega
  | succ b ih =>
    cases w with
    | nil => simp at hb
    | cons i v =>
      have hi := hb.trans (hm (Nat.zero_le _))
      rw [index_zero,height_cons] at hi
      rw [index_succ] at hb
      obtain ⟨hv,hf⟩ := ih (sorted_tail hm) hb
      rw [size_cons,List.drop_succ_cons,Nat.mul_succ (k+1) (b+1)]
      constructor
      · omega
      · intro he
        rw [fill_step,hf (by omega)]
        congr 1; omega

structure Record where
  rank : ℕ
  bits : ℕ
  shape : Trace

def rest (h b : ℕ) (z : Report) : Record :=
  ⟨z.rank,z.logOrder - 2*h*(b+1),fun j => z.widths (b+1+j)⟩

def initial (z : Report) : Record := ⟨z.rank,z.logOrder,z.widths⟩

def residual (e h b : ℕ) (w : Word) := rest h b (report (encode e w))
def original (e : ℕ) (w : Word) := initial (report (encode e w))

def onGraph (z : Record) : Prop := z.bits = massLog z.shape ∧ z.bits ≠ 0

theorem graph_test (e : ℕ) (v : Word) : onGraph (original e v) ↔ v ≠ [] := by
  change ((report (encode e v)).logOrder = (report (encode e v)).logOrder ∧
    (report (encode e v)).logOrder ≠ 0) ↔ _
  rw [order_word]
  simp [size_zero]

theorem flat_residual (e k b : ℕ) (v : Word) :
    residual e (k+1) b (fill k b [] v) = original e v := by
  simp only [residual,original,rest,initial,order_word,width_word]
  congr 1
  · exact (stable_word e _).trans (stable_word e v).symm
  · have hf := extra_fill k b (p := []) (by simp) v
    simpa only [extra,size_nil,zero_add] using hf
  · funext j
    rw [next_fill _ _ (by simp : ([] : Word).length ≤ b),width_word]

theorem flat_only {e k b : ℕ} {w : Word} (hw : (pre e).w w ≠ 0)
    (hb : k+1 ≤ index w b) (hg : onGraph (residual e (k+1) b w)) :
    fill k b [] (w.drop (b+1)) = w := by
  obtain ⟨hl,ht⟩ := flat_criterion (pre_sorted hw) hb
  have hsh : (residual e (k+1) b w).shape = (report (encode e (w.drop (b+1)))).widths := by
    funext j
    change (report (encode e w)).widths (b+1+j) = _
    rw [width_word,width_word,index,index,List.drop_drop]
  have hx := hg.1
  rw [hsh] at hx
  change (report (encode e w)).logOrder - 2*(k+1)*(b+1) =
    (report (encode e (w.drop (b+1)))).logOrder at hx
  rw [order_word,order_word,Nat.mul_assoc 2] at hx
  exact ht (by omega)

end Levels.Path
