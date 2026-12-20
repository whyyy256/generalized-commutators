module

public import Commutators.Trace
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Trace duality and the exact solvability criterion for one free slot. -/
@[expose] public noncomputable section
open Matrix Equiv Module
namespace GC
variable {K : Type*} [Field K] {d n : ℕ}

def pairing : Mat K d →ₗ[K] Dual K (Mat K d) where
  toFun M := (Matrix.traceLinearMap _ K K).comp (LinearMap.mul K _ M)
  map_add' X Y := by ext; simp
  map_smul' r X := by ext; simp

theorem pair_apply (M N : Mat K d) : pairing M N = trace (M*N) := rfl

theorem pair_injective : Function.Injective (pairing (K:=K) (d:=d)) := by
  intro X Y h
  exact Matrix.ext_iff_trace_mul_right.mpr fun Z => DFunLike.congr_fun h Z

theorem pair_surjective : Function.Surjective (pairing (K:=K) (d:=d)) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp pair_injective

theorem range_iff (T : Mat K d →ₗ[K] Mat K d)
    (skew : ∀ X Y, trace (Y * T X) = -trace (X * T Y)) (C : Mat K d) :
    (∃ X, T X = C) ↔ ∀ Y, T Y = 0 → trace (Y*C) = 0 := by
  constructor
  · rintro ⟨X,rfl⟩ Y h
    rw [skew, h]; simp
  intro h
  by_contra hn
  obtain ⟨f,hf,hle⟩ := Submodule.exists_le_ker_of_notMem (show C ∉ T.range from hn)
  obtain ⟨Y,rfl⟩ := pair_surjective f
  apply hf
  apply h
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  have hx : trace (Y * T X) = 0 := hle (show T X ∈ T.range from ⟨X,rfl⟩)
  rw [skew] at hx
  simpa using hx

private theorem rotate_zero (i : Fin (n+1)) : (finRotate (n+1) ^ i.val) 0 = i := by
  have e (k : ℕ) (hk : k < n+1) : (finRotate (n+1) ^ k) 0 = ⟨k,hk⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih (by omega), finRotate_of_lt (by omega)]
  exact e i.val i.isLt

private theorem rotate_trace (B : Fin (n+1) → Mat K d) (k : ℕ) :
    trace (word (B ∘ ⇑(finRotate (n+1) ^ k))) = trace (word B) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Perm.coe_mul, ← Function.comp_assoc, word_rotate, trace_mul_comm]
    rw [word_cons (B ∘ _)] at ih
    exact ih

/-- In odd length each cyclic class contributes its size times the sum
over products with the distinguished letter at the far left. -/
theorem cyclic_trace (hn : Even n) (Y : Mat K d) (B : Fin n → Mat K d) :
    trace (alt K (n+1) (Fin.cons Y B)) = (↑(n+1 : ℕ) : K) * trace (Y * alt K n B) := by
  let V : Fin (n+1) → Mat K d := Fin.cons Y B
  let F := fun σ : Perm (Fin (n+1)) => Perm.sign σ • trace (word (V ∘ σ))
  let G := fun i : Fin (n+1) => ∑ σ : Perm (Fin (n+1)), if σ i = 0 then F σ else 0
  have total : trace (alt K (n+1) V) = ∑ i, G i := by
    rw [expansion, trace_sum]
    unfold G
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [trace_smul, ← Equiv.eq_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true, F]
  have eq (i : Fin (n+1)) : G 0 = G i := by
    let r := finRotate (n+1) ^ i.val
    have hr : Perm.sign r = 1 := by simp [r, sign_finRotate, hn.neg_one_pow]
    have rot : r 0 = i := rotate_zero i
    unfold G
    rw [← Equiv.sum_comp (Equiv.mulRight r)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.coe_mulRight, Perm.mul_apply, rot, F, map_mul, hr, mul_one,
      Perm.coe_mul, ← Function.comp_assoc]
    rw [rotate_trace]
  have first : G 0 = trace (Y * alt K n B) := by
    unfold G
    rw [← Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · rw [expansion, Finset.mul_sum, trace_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;>
        simp [h, F, word_cons, Perm.decomposeFin.symm_sign, V, Function.comp_def, Units.smul_def]
    · intro j _ hj; simp [hj]
  rw [total]
  simp_rw [← eq, first]
  simp [nsmul_eq_mul]

def complete (B : Fin n → Mat K d) : Mat K d →ₗ[K] Mat K d :=
  (alt K (n+1)).toMultilinearMap.toLinearMap (Fin.cons 0 B) 0

theorem complete_apply (B : Fin n → Mat K d) (X : Mat K d) :
    complete B X = alt K (n+1) (Fin.cons X B) := by
  change alt K (n+1) (Function.update (Fin.cons 0 B) 0 X) = _
  congr 1
  funext i
  cases i using Fin.cases <;> simp

theorem skew_completion [CharZero K] (hn : Odd n) (B : Fin n → Mat K d) (X Y : Mat K d) :
    trace (Y * complete B X) = -trace (X * complete B Y) := by
  have he : Even (n+1) := hn.add_one
  have sw : (Fin.cons Y (Fin.cons X B) : Fin (n+2) → Mat K d) ∘ swap 0 1 =
      Fin.cons X (Fin.cons Y B) := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases i using Fin.cases with
      | zero => simp
      | succ j =>
        have hj : j.succ.succ ≠ (1 : Fin (n+2)) := by
          change j.succ.succ ≠ (0 : Fin (n+1)).succ
          exact fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)
        simp [swap_apply_def,hj]
  apply mul_left_cancel₀ (show (↑(n+2 : ℕ) : K) ≠ 0 by exact_mod_cast (by omega : n+2 ≠ 0))
  rw [mul_neg, complete_apply, complete_apply, ← cyclic_trace he, ← cyclic_trace he,
    ← sw, AlternatingMap.map_perm, Perm.sign_swap (by rw [← Fin.succ_zero_eq_one]; simp : (0 : Fin (n+2)) ≠ 1)]
  simp [Units.smul_def]

theorem completion_iff [CharZero K] (hn : Odd n) (B : Fin n → Mat K d) (C : Mat K d) :
    (∃ X, alt K (n+1) (Fin.cons X B) = C) ↔
      ∀ Y, alt K (n+1) (Fin.cons Y B) = 0 → trace (Y*C) = 0 := by
  simpa only [complete_apply] using range_iff (complete B) (skew_completion hn B) C

end GC
