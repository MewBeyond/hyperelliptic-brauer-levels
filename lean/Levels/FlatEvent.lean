import Levels.FlatWeight

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

variable {e h : ℕ} (he : e ≤ 1) (hh : 0 < h)

include he in
theorem flat_push (k b : ℕ) (B : Record → Prop) :
    (pre e).prob (fun w => (∃ v, fill k b [] v = w) ∧ B (residual e (k+1) b w))
      / deep e (k+1) b = share e (k+1) b B := by
  have hd : ([] : Word).length ≤ b := Nat.zero_le _
  have hp := (post e (k+1)).push (pre e) (fun _ => True)
    (fun w => ∃ v, fill k b [] v = w) (fill k b [])
    (entrance (e+2*(k+1)) * q (e+2*(k+1))^b)
    (fun _ _ _ _ hv => (fill_unique hd hd hv).2)
    (fun _ _ ⟨v,hv⟩ => ⟨v,trivial,hv⟩)
    (fun v _ => ⟨⟨v,rfl⟩,plateau_factor he k b v⟩)
    (fun w => B (residual e (k+1) b w))
  simp only [true_and,flat_residual] at hp
  rw [hp,share,flatWeight]
  ring

include he hh

theorem share_le (b : ℕ) (B : Record → Prop) :
    share e h b B ≤ renewal e h b B := by
  obtain _|k := h
  · omega
  rw [← flat_push he,renewal]
  apply div_le_div_of_nonneg_right _ (deep_nn _ _ _)
  apply Mass.mono
  rintro _ _ ⟨⟨v,rfl⟩,hv⟩
  exact ⟨(index_fill k b (by simp : ([] : Word).length ≤ b) v).ge,hv⟩

theorem graph_equal (b : ℕ) : renewal e h b onGraph = share e h b onGraph := by
  apply le_antisymm _ (share_le he hh _ _)
  obtain _|k := h
  · omega
  rw [← flat_push he,renewal]
  apply div_le_div_of_nonneg_right _ (deep_nn _ _ _)
  apply Mass.mono
  rintro w hw ⟨hb,hg⟩
  exact ⟨⟨_,flat_only hw hb hg⟩,hg⟩

theorem graph_gap (b : ℕ) :
    ordinary e onGraph - renewal e h b onGraph = renewalError e h b := by
  have h₁ := (pre e).total_split (fun v => v = [])
  have h₂ := (post e h).total_split (fun v => v = [])
  rw [Mass.point,pre_nil] at h₁
  rw [Mass.point,post_nil] at h₂
  have h₃ : (fun v => onGraph (original e v)) = (fun v => ¬ v = []) :=
    funext fun v => propext (graph_test e v)
  rw [graph_equal he hh,share,ordinary,renewalError,h₃,eq_sub_of_add_eq' h₁,eq_sub_of_add_eq' h₂]

theorem renewal_complement (b : ℕ) (B : Record → Prop) :
    renewal e h b B + renewal e h b (fun v => ¬B v) = 1 := by
  rw [renewal,renewal,← add_div,← Mass.split]
  exact div_self (deep_pos he hh b).ne'

end Levels.Path
