import Levels.ModelGroup

noncomputable section

open Finset

namespace Levels

open scoped Classical

variable {G : Type} [AddCommGroup G]

theorem from_cyclic {n : ℕ} {x : G} (h : n • x = 0) :
    ∃ f : ZMod n →+ G, f 1 = x := by
  let φ : ℤ →+ G := zmultiplesHom G x
  have hz : φ n = 0 := by
    change (n : ℤ) • x = 0
    simpa using h
  refine ⟨ZMod.lift n ⟨φ,hz⟩,?_⟩
  have ht := ZMod.lift_coe n (A := G) ⟨φ,hz⟩ (1 : ℤ)
  rw [Int.cast_one] at ht
  exact ht.trans (one_smul ℤ x)

theorem lift_one {b : ℕ} (x : ↥(slice G b)) :
    ∃ f : Cyc (b+1) →+ G, (2^b : ℕ) • f 1 = x.val := by
  obtain ⟨y,hy⟩ := mem_mult.mp (mem_slice.mp x.property).1
  have hd : (2^(b+1) : ℕ) • y = 0 := by
    rw [pow_succ',mul_smul,hy]
    exact (mem_slice.mp x.property).2
  obtain ⟨f,hf⟩ := from_cyclic hd
  exact ⟨f,by rw [hf,hy]⟩

def assemble {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
    (f : ∀ i, V i →+ G) : (∀ i, V i) →+ G :=
  AddMonoidHom.mk' (fun z => ∑ i, f i (z i)) fun _ _ => by
    simp only [Pi.add_apply,map_add,sum_add_distrib]

theorem assemble_single {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] (f : ∀ i, V i →+ G) (i : ι) (v : V i) :
    assemble f (Pi.single i v) = f i v := by
  change ∑ j, f j (Pi.single i v j) = _
  rw [sum_eq_single i _ (by simp),Pi.single_eq_same]
  exact fun _ _ hn => by rw [Pi.single_eq_of_ne hn,map_zero]

theorem lift_basis {M : Type} [AddCommGroup M] [Module Bit M] {b k : ℕ}
    (π : M →+ ↥(slice G b)) (u : Module.Basis (Fin k) Bit M) :
    ∃ f : (Fin k → Cyc (b+1)) →+ G,
      ∀ x : M, ∃ y, (2^b : ℕ) • f y = (π x).val := by
  choose f hf using fun i => lift_one (π (u i))
  refine ⟨assemble f,fun x => ?_⟩
  let c := fun i => (u.repr x i).val
  have hh : ∑ i, c i • u i = x := by
    simp only [c,← Nat.cast_smul_eq_nsmul Bit,ZMod.natCast_zmod_val,u.sum_repr]
  let j := (slice G b).subtype.comp π
  refine ⟨(fun i => c i • (1 : Cyc (b+1))),?_⟩
  change (2^b : ℕ) • (∑ i, f i (c i • (1 : Cyc (b+1)))) = j x
  conv_rhs => rw [← hh,map_sum]
  rw [smul_sum]
  apply sum_congr rfl
  intro i _
  rw [map_nsmul,smul_comm,map_nsmul,hf i]
  rfl

end Levels
