import Levels.Change
import Levels.Factor
import Levels.FillInverse

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

def deep (e h b : ℕ) := (pre e).prob (fun w => h ≤ index w b)
def atom (e h b : ℕ) := (pre e).prob (fun w => index w b = h)
def pair (e h : ℕ) := (pre (e+2*h)).prod (post e h)
def prefixCDF (s b : ℕ) := (pre s).prob (fun p => p.length ≤ b)
def missed (s b : ℕ) := mainC s * (pre s).prob (fun p => b < p.length)
def hit (e h i : ℕ) := (pre e).prob (Hit (h-1) i)

theorem atom_nn (e h b : ℕ) : 0 ≤ atom e h b := (pre _).nn_prob _
theorem deep_nn (e h b : ℕ) : 0 ≤ deep e h b := (pre _).nn_prob _
theorem deep_le (e h b : ℕ) : deep e h b ≤ 1 := (pre _).le_one _
theorem deep_series (e h b : ℕ) :
    HasSum (fun i => atom e (h+i) b) (deep e h b) :=
  (pre e).tail_all (fun w => index w b) h

theorem deep_split (e h b : ℕ) : deep e h b = atom e h b + deep e (h+1) b := by
  rw [deep,(pre e).split _ (fun w => index w b = h)]
  congr 1
  · exact (pre e).congr fun i _ => by omega
  · exact (pre e).congr fun i _ => by omega

theorem missed_nn (s b : ℕ) : 0 ≤ missed s b :=
  mul_nonneg (mainC_pos _).le ((pre _).nn_prob _)

theorem hit_split (s b : ℕ) :
    mainC s * prefixCDF s b + missed s b = mainC s := by
  rw [prefixCDF,missed,← mul_add]
  have ht := (pre s).total_split (fun p => p.length ≤ b)
  simp only [not_le] at ht
  rw [ht,mul_one]

variable {e : ℕ} (he : e ≤ 1)
include he

theorem cut (k b : ℕ) (P : Word → Prop) :
    (pre e).prob (fun w => index w b = k+1 ∧ P w) =
      (mainC (e+2*(k+1)) * q (e+2*(k+1))^b) *
      (pair e (k+1)).prob
        (fun z => z.1.length ≤ b ∧ P (fill k b z.1 z.2)) := by
  apply Mass.push _ _ (fun z : Word × Word => z.1.length ≤ b) _
    (fun z => fill k b z.1 z.2)
  · rintro ⟨p,v⟩ ⟨l,w⟩ hp hl hf
    exact Prod.ext (fill_unique hp hl hf).1 (fill_unique hp hl hf).2
  · intro j hj hr
    obtain ⟨p,v,hp,hf⟩ := unfill (pre_sorted hj) hr
    exact ⟨(p,v),hp,hf⟩
  · rintro ⟨p,v⟩ hp
    exact ⟨index_fill k b hp v,fill_factor he k b hp v⟩

theorem atom_eq {h : ℕ} (hh : 0 < h) (b : ℕ) :
    atom e h b = (mainC (e+2*h) * q (e+2*h)^b) * prefixCDF (e+2*h) b := by
  obtain _|k := h
  · omega
  simpa only [atom,and_true,pair,Mass.left (pre (e+2*(k+1))) (post e (k+1)) (fun p => p.length ≤ b),prefixCDF] using cut he k b (fun _ => True)

theorem hit_eq {h : ℕ} (hh : 0 < h) (i : ℕ) :
    hit e h i = (mainC (e+2*h) * q (e+2*h)^i) *
      (pre (e+2*h)).prob (fun p => p.length = i) := by
  obtain _|k := h
  · omega
  have hx : hit e (k+1) i =
      (pre e).prob (fun w => index w i = k+1 ∧ Hit k i w) :=
    (pre e).congr fun _ _ => ⟨fun h => ⟨h.1,h⟩,And.right⟩
  rw [hx,cut he,pair,← Mass.left (pre (e+2*(k+1))) (post e (k+1)) (fun p => p.length = i)]
  congr 1
  apply Mass.congr
  rintro ⟨p,v⟩ _
  constructor
  · rintro ⟨hp,hw⟩
    exact (first_fill k i hp v).unique hw
  · intro hp
    change p.length = i at hp
    refine ⟨hp.le,?_⟩
    simpa only [hp] using first_fill k i hp.le v

end Levels.Path
