import Levels.JointLaw

noncomputable section

open scoped Classical

namespace Levels

/-- Further successful levels after the test at b. -/
def delay (h b : ℕ) (W : Trace) : ℕ :=
  if hd : ∃ j, W (b+j+1) < 2*h then Nat.find hd else 0

theorem delay_iff {h b : ℕ} {W : Trace} (hh : 0 < h)
    (hm : Antitone W) (ht : ∃ i, Ends W i) (hb : 2*h ≤ W b) (k : ℕ) :
    k ≤ delay h b W ↔ 2*h ≤ W (b+k) := by
  obtain ⟨i,hi⟩ := ht
  have hd : ∃ j, W (b+j+1) < 2*h := ⟨i, by rw [hi _ (by omega)]; omega⟩
  rw [delay,dif_pos hd]
  constructor
  · cases k with
    | zero => exact fun _ => hb
    | succ m =>
      intro hkm
      exact not_lt.mp (Nat.find_min hd (show m < Nat.find hd from hkm))
  · intro hk
    by_contra! hx
    have hh' := Nat.find_spec hd
    exact (not_le.mpr hh') (hk.trans (hm (by omega)))

namespace Batch

variable {g : ℕ} {S : Batch g} (hg : 2 ≤ g) (ha : S.Arithmetic)
include hg ha

theorem delay_event {h b : ℕ} (hh : 0 < h) {i : S.I} (hi : S.event h b i) (k : ℕ) :
    k ≤ delay h b (S.twist i).observe.widths ↔ S.event h (b+k) i := by
  letI := ((ha i).marked 0).finite
  have hp := ((ha i).marked 0).primary
  have hb := (witness_iff (ha i).marked hg _ _).mp hi
  exact (delay_iff hh (fun _ _ => width_anti _ _) hp.width_ends hb k).trans
    (witness_iff (ha i).marked hg _ _).symm

end Batch

namespace Path

def runLength (h b : ℕ) (w : Word) := delay h b (fun i => 2 * index w i)
def runJoint (e h b : ℕ) (P : ℕ → Prop) :=
  (pre e).prob (fun w => h ≤ index w b ∧ P (runLength h b w))
def runLaw (e h b : ℕ) (P : ℕ → Prop) := runJoint e h b P / deep e h b

theorem run_tail {h : ℕ} (hh : 0 < h) (e b k : ℕ) :
    runJoint e h b (fun j => k ≤ j) = deep e h (b+k) := by
  apply Mass.congr
  intro w hw
  have hm : Antitone fun i => 2 * index w i :=
    fun _ _ hij => Nat.mul_le_mul_left _ (pre_sorted hw hij)
  have ht : Ends (fun i => 2 * index w i) w.length := by
    intro i hi
    simp only [word_end w i hi,mul_zero]
  by_cases hb : h ≤ index w b
  · have hc := delay_iff hh hm ⟨_,ht⟩ (Nat.mul_le_mul_left 2 hb) k
    simpa only [hb,true_and,runLength,Nat.mul_le_mul_left_iff (by decide : 0 < 2)] using
      (and_iff_right hb).trans hc
  · have hn := pre_sorted hw (Nat.le_add_right b k)
    omega

theorem run_atom {h : ℕ} (hh : 0 < h) (e b k : ℕ) :
    runJoint e h b (fun j => j = k) = deep e h (b+k) - deep e h (b+k+1) := by
  rw [← run_tail hh, show b+k+1=b+(k+1) by omega,← run_tail hh]
  apply eq_sub_of_add_eq
  unfold runJoint
  conv_rhs => rw [(pre e).split _ (fun w => runLength h b w = k)]
  congr 1 <;> apply Mass.congr <;> intro w _ <;> omega

end Path
end Levels
