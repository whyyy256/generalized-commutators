module

public import Commutators.Lengths
public import Commutators.Small

/-! Coefficients of homogeneous relations for a fixed input.
All word orders are separate coordinates, including repeated letters. -/
@[expose] public noncomputable section
open Module
namespace GC
variable {K : Type*} [Field K] {l d m s : ℕ}

def evalMap (A : Fin l → Mat K d) (m : ℕ) :
    ((Fin m → Fin l) → K) →ₗ[K] Mat K d :=
  Fintype.linearCombination K (fun w => word (A ∘ w))

theorem eval_range (A : Fin l → Mat K d) (m : ℕ) :
    (evalMap A m).range = words A m := Fintype.range_linearCombination _ _

theorem relations_dim (A : Fin l → Mat K d) (m : ℕ) :
    finrank K (words A m) + finrank K (evalMap A m).ker = l^m := by
  rw [← eval_range,LinearMap.finrank_range_add_finrank_ker,finrank_pi,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

/-- For s independently chosen equations, the codimension of the
coefficient fibre over fixed A is s times the word-space dimension. -/
theorem fiber_dim (A : Fin l → Mat K d) (m s : ℕ) :
    s * finrank K (words A m) + finrank K (Fin s → (evalMap A m).ker) = s * l^m := by
  rw [← relations_dim A m,Nat.mul_add]
  simp [Module.finrank_pi_fintype]

theorem relation_bound {A : Fin l → Mat K d} {c : Fin s → (Fin m → Fin l) → K}
    (sol : Solution c A) (hc : LinearIndependent K c) :
    s + finrank K (words A m) ≤ l^m := by
  have sub : Submodule.span K (Set.range c) ≤ (evalMap A m).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (sol.2 i)
  have h := Submodule.finrank_mono sub
  rw [finrank_span_eq_card hc,Fintype.card_fin] at h
  rw [add_comm,← relations_dim A m]
  exact Nat.add_le_add_left h _

theorem word_growth (A : Fin l → Mat K d) (hu : IsUnit (alt K l A)) (m k : ℕ) :
    finrank K (words A m) ≤ finrank K (words A (m+l*k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← add_assoc]
    exact ih.trans (by rw [← dim_map A hu (m+l*k)]
                       exact Submodule.finrank_mono (extend_words A _))

/-- A bound involving only the three parameters, for m congruent to 1. -/
theorem relation_bound_one [NeZero d] {A : Fin l → Mat K d}
    {c : Fin s → (Fin m → Fin l) → K} (sol : Solution c A)
    (hc : LinearIndependent K c) (k : ℕ) (hm : m = 1 + l*k) :
    s+l ≤ l^m := by
  have h : Submodule.span K (Set.range A) ≤ words A 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨fun _ => i,by simp [word]⟩
  have e := Submodule.finrank_mono h
  rw [finrank_span_eq_card (independent sol.1.ne_zero),Fintype.card_fin] at e
  apply le_trans _ (relation_bound sol hc)
  rw [hm]
  exact Nat.add_le_add_left (e.trans (word_growth A sol.1 1 k)) _

end GC
