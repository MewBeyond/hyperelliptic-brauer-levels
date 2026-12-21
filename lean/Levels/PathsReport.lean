import Levels.PathMass
import Levels.Observations
import Levels.ModelGroup

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def encode (e : ℕ) (w : Word) : Trace := fun b => e + 2 * index w b

theorem word_end (w : Word) : Ends (index w) w.length := by
  intro i hi
  have h := index_pos w i
  omega

theorem stable_word (e : ℕ) (w : Word) : stable (encode e w) = e := by
  apply StableAt.stable_eq
  exact ⟨w.length,fun i hi => by simp [encode,word_end w i hi]⟩

theorem columns_word (e : ℕ) (w : Word) :
    columns (encode e w) = fun i => 2 * index w i := by
  funext i
  rw [columns,stable_word]
  simp [encode]

theorem cutoff_word (e : ℕ) (w : Word) :
    cutoff (columns (encode e w)) = w.length := by
  classical
  have ht : Ends (columns (encode e w)) w.length := by
    intro i hi
    simp only [columns_word,word_end w i hi,mul_zero]
  have he : ∃ i, Ends (columns (encode e w)) i := ⟨_,ht⟩
  rw [cutoff,dif_pos he]
  apply le_antisymm (Nat.find_min' he ht)
  by_contra! hb
  have hn := Nat.find_spec he (Nat.find he) le_rfl
  rw [congrFun (columns_word e w) (Nat.find he)] at hn
  have h := (index_pos w _).mpr hb
  omega

theorem index_sum (w : Word) : ∑ i ∈ range w.length, index w i = size w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.length_cons,sum_range_succ',size_cons]
    simp only [index_succ,ih,index_zero,height_cons,add_comm]

theorem order_word (e : ℕ) (w : Word) :
    (report (encode e w)).logOrder = 2 * size w := by
  change massLog _ = _
  rw [massLog,cutoff_word,columns_word,block]
  simp only [zero_add,← mul_sum,index_sum]

theorem width_word (e : ℕ) (w : Word) (b : ℕ) :
    (report (encode e w)).widths b = 2 * index w b := by
  exact congrFun (columns_word e w) b

theorem width_deep (e : ℕ) (w : Word) (b h : ℕ) :
    2*h ≤ (report (encode e w)).widths b ↔ h ≤ index w b := by
  rw [width_word]; omega

theorem order_lower {e : ℕ} {w : Word} (hw : (pre e).w w ≠ 0) {b h : ℕ}
    (hb : h ≤ index w b) : 2*h*(b+1) ≤ 2*size w := by
  rw [← order_word e]
  apply width_floor (w := columns (encode e w))
  · refine ⟨w.length,?_⟩
    rw [columns_word]
    exact fun i hi => by simp only [word_end w i hi,mul_zero]
  · rw [columns_word]
    exact fun _ _ hij => Nat.mul_le_mul_left _ (pre_sorted hw hij)
  · exact (width_deep e w b h).mpr hb

theorem model_multiplicity {e : ℕ} {w : Word} (hw : (pre e).w w ≠ 0) (d : Trace) :
    (report (encode e w)).multiplicity d =
      number (fun x : Shape (columns (encode e w)) w.length => x ≠ 0 ∧ trajectory x = d) := by
  have hm : Antitone (columns (encode e w)) := by
    rw [columns_word]
    exact fun _ _ hij => Nat.mul_le_mul_left _ (pre_sorted hw hij)
  have he : Ends (columns (encode e w)) w.length := by
    intro i hi
    simp only [columns_word,word_end w i hi,mul_zero]
  exact (shape_traces hm he (fun u => u = d)).symm

end Levels.Path
