import Levels.Arrival

noncomputable section

open Finset

namespace Levels.Path

open Mat Filter Topology

theorem up_height (h : ℕ) (p w : Word) (hw : height w = h) :
    height (up h p ++ w) = h + height p := by
  cases p with
  | nil => simpa [up]
  | cons i p => simp [up]; omega

theorem up_gate (h j a : ℕ) : gate (h+j) (h+a) = gate j a := by
  simp [gate,show h+j-(h+a) = j-a by omega]

theorem block_eq {e : ℕ} (he : e ≤ 1) (j : ℕ) :
    blockWeight (t e) j = q (e+2*j) := by
  rw [q_shift,(parity_init he).1,one_mul]

theorem raise_factor {e : ℕ} (he : e ≤ 1) (h : ℕ) (p w : Word) (hw : height w = h) :
    W (t e) (up h p ++ w) =
      q (e+2*h) ^ p.length * W (t (e+2*h)) p * W (t e) w := by
  induction p with
  | nil => simp [W_empty,up]
  | cons i p ih =>
    change W (t e) ((i+h) :: (up h p ++ w)) = _
    rw [W_head,up_height h p w hw,ih,show i+h+1 = h+(i+1) by omega,up_gate,
      block_eq he,show e+2*(h+(i+1)) = e+2*h+2*(i+1) by omega,q_shift (e+2*h),
      W_head,List.length_cons,pow_succ]
    ring

theorem plateau_factor {e : ℕ} (he : e ≤ 1) (k b : ℕ) (v : Word) :
    (pre e).w (fill k b [] v) =
      entrance (e+2*(k+1)) * q (e+2*(k+1)) ^ b * (post e (k+1)).w v := by
  induction b generalizing v with
  | zero => simpa using pre_cons he k v
  | succ b ih =>
    have hf : fill k (b+1) [] v = fill k b [] (k :: v) := by
      rw [fill_nil,fill_nil,List.replicate_succ',List.append_assoc]; rfl
    rw [hf,ih,post_cons he,holding,pow_succ]
    ring

/-- Exact mass of a reconstructed path, including the fresh suffix. -/
theorem fill_factor {e : ℕ} (he : e ≤ 1) (k b : ℕ) {p : Word} (hp : p.length ≤ b)
    (v : Word) : (pre e).w (fill k b p v) =
      (mainC (e+2*(k+1)) * q (e+2*(k+1)) ^ b) *
        (((pre (e+2*(k+1))).prod (post e (k+1))).w (p,v)) := by
  let w := fill k (b-p.length) [] v
  have hf : fill k b p v = up (k+1) p ++ w := by
    simp only [w,fill_nil]; rfl
  have h := plateau_factor he k (b-p.length) v
  rw [entrance_split] at h
  change aInf (t e) * W (t e) w = _ at h
  rw [hf]
  change aInf (t e) * W (t e) (up (k+1) p ++ w) =
    _ * (aInf (t (e+2*(k+1))) * W (t (e+2*(k+1))) p * (post e (k+1)).w v)
  rw [raise_factor he _ _ _ (fill_head k _ v),
    ← mul_assoc, mul_right_comm, h,
    show q (e+2*(k+1))^b =
        q (e+2*(k+1))^(b-p.length) * q (e+2*(k+1))^p.length by
      rw [← pow_add,Nat.sub_add_cancel hp]]
  ring

end Levels.Path
