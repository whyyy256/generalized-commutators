module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! Standard polynomials, changes of generators, and the two cofactor expansions. -/
@[expose] public noncomputable section
open Equiv Matrix
namespace GC
variable {K R : Type*} [Field K] [Ring R] [Algebra K R] {l : ℕ}

/-- Noncommutative product in the order of the indices. -/
def word (A : Fin l → R) : R := (List.ofFn A).prod

/-- No division by a factorial, even in positive characteristic. -/
def alt (K : Type*) [Field K] [Algebra K R] (l : ℕ) : R [⋀^Fin l]→ₗ[K] R :=
  (MultilinearMap.mkPiAlgebraFin K l R).alternatization

theorem expansion (A : Fin l → R) :
    alt K l A = ∑ σ : Perm (Fin l), Perm.sign σ • word (A ∘ σ) := by
  simp only [alt, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply, word,
    Function.comp_def]

theorem independent {A : Fin l → R} (h : alt K l A ≠ 0) : LinearIndependent K A :=
  by_contra fun hd => h ((alt K l).map_linearDependent _ hd)

abbrev Mat (K : Type*) (d : ℕ) := Matrix (Fin d) (Fin d) K

variable {d : ℕ}

theorem change_generators (A : Fin l → Mat K d) (P : Mat K l) :
    alt K l (fun i => ∑ j, P i j • A j) = P.det • alt K l A := by
  ext a b
  let F := (entryLinearMap K K a b).compAlternatingMap
    ((alt K l).compLinearMap (Fintype.linearCombination K A))
  have h := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det (Pi.basisFun K (Fin l)) F) (fun i j => P i j)
  change F (fun i j => P i j) = F (Pi.basisFun K (Fin l)) • (Pi.basisFun K (Fin l)).det (fun i j => P i j) at h
  rw [Pi.basisFun_det_apply, smul_eq_mul, mul_comm] at h
  simp [F, Pi.basisFun_apply, Fintype.linearCombination_apply, Pi.single_apply] at h
  exact h

@[simp] theorem word_cons (A : Fin (l+1) → R) :
    word A = A 0 * word (fun i : Fin l => A i.succ) := by
  simp [word, List.ofFn_succ]

theorem word_rotate (A : Fin (l+1) → R) :
    word (A ∘ finRotate (l+1)) = word (fun i : Fin l => A i.succ) * A 0 := by
  have e : A ∘ finRotate (l+1) = Fin.snoc (Fin.tail A) (A 0) := by
    rw [Fin.snoc_eq_cons_rotate, Fin.cons_self_tail]
    rfl
  rw [e, word, List.ofFn_succ', List.concat_eq_append, List.prod_append]
  simp [word, Fin.tail]

/-- Delete slot i after moving it to the front by a swap. -/
def rest (A : Fin (l+1) → R) (i : Fin (l+1)) (j : Fin l) := A (swap 0 i j.succ)

def cof (K : Type*) [Field K] [Algebra K R] (A : Fin (l+1) → R) (i : Fin (l+1)) :=
  (if i = 0 then (1 : ℤˣ) else -1) • alt K l (rest A i)

theorem left_expansion (A : Fin (l+1) → R) :
    alt K (l+1) A = ∑ i, A i * cof K A i := by
  rw [expansion, ← Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cof, expansion, Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [word_cons, Perm.decomposeFin.symm_sign, mul_smul]
  simp only [Function.comp_apply, Perm.decomposeFin_symm_apply_zero,
    Perm.decomposeFin_symm_apply_succ, rest, Units.smul_def, mul_smul_comm, Function.comp_def]

theorem right_expansion (A : Fin (l+1) → R) :
    (-1 : ℤˣ)^l • alt K (l+1) A = ∑ i, cof K A i * A i := by
  let r := finRotate (l+1)
  have h : Perm.sign r = (-1 : ℤˣ)^l := by simp [r, sign_finRotate]
  rw [← h, expansion, ← Equiv.sum_comp (Equiv.mulRight r), Finset.smul_sum]
  simp only [Equiv.coe_mulRight, map_mul, ← mul_smul]
  have hr : ∀ σ : Perm (Fin (l+1)), Perm.sign r * (Perm.sign σ * Perm.sign r) = Perm.sign σ := by
    intro σ
    rcases Int.units_eq_one_or (Perm.sign r) with he|he <;> simp [he]
  simp only [hr]
  rw [← Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cof, expansion, Finset.smul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Perm.decomposeFin.symm_sign, mul_smul, Perm.coe_mul, ← Function.comp_assoc, word_rotate]
  simp only [Function.comp_apply, Perm.decomposeFin_symm_apply_zero,
    Perm.decomposeFin_symm_apply_succ, rest, Units.smul_def, smul_mul_assoc, Function.comp_def]

end GC
