module

public import Commutators.Shifts

/-! The two normal forms for binary quadratic relations. -/
@[expose] public noncomputable section
open Matrix
namespace GC
variable {K : Type*} [Field K] {d : ℕ} {X Y : Mat K d} {q : K}

def br {R : Type*} [Ring R] (A B : R) := A*B - B*A

theorem unit_scale (M : Mat K d) {a : K} (ha : a ≠ 0) :
    IsUnit (a • M) ↔ IsUnit M := by
  simp only [isUnit_iff_isUnit_det, det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff]
  exact and_iff_right (pow_ne_zero _ ha)

theorem unit_factors (M N : Mat K d) :
    IsUnit (M*N) ↔ IsUnit M ∧ IsUnit N := by
  simp [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem q_bracket (h : X*Y = q • (Y*X)) :
    br X Y = (q-1) • (Y*X) := by rw [br, h, sub_smul, one_smul]

theorem q_factors [NeZero d] (h : X*Y = q • (Y*X)) (u : IsUnit (br X Y)) :
    q ≠ 1 ∧ IsUnit Y ∧ IsUnit X := by
  rw [q_bracket h] at u
  have hn : q ≠ 1 := fun e => u.ne_zero (by simp [e])
  exact ⟨hn, (unit_factors _ _).mp ((unit_scale _ (sub_ne_zero.mpr hn)).mp u)⟩

theorem q_period [NeZero d] (h : X*Y = q • (Y*X)) (u : IsUnit (br X Y)) :
    q^d = 1 := by
  obtain ⟨_,hy,hx⟩ := q_factors h u
  have e := congrArg Matrix.det h
  rw [det_mul_comm, det_smul, Fintype.card_fin] at e
  exact mul_right_cancel₀ ((isUnit_iff_isUnit_det _).mp (hy.mul hx)).ne_zero
    (e.symm.trans (one_mul _).symm)

/-- The wraparound step uses precisely q^d = 1. -/
theorem q_witness [NeZero d] (hq : q^d = 1) :
    ∃ X Y : Mat K d, IsUnit X ∧ IsUnit Y ∧ X*Y = q • (Y*X) := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    refine ⟨diagonal (fun i => q^i.val), shift (finRotate (n+1)) (fun _ => 1),
      isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (pow_ne_zero _ hq0)),
      (shift_unit _ _).mpr (by simp), ?_⟩
    ext i j
    rw [diagonal_mul, Matrix.smul_apply, mul_diagonal, smul_eq_mul]
    by_cases e : i = finRotate (n+1) j
    · subst i
      simp only [shift, of_apply, ite_true, mul_one, one_mul, coe_finRotate]
      split
      · subst j; simpa [pow_succ'] using hq.symm
      · rw [pow_succ']
    · simp only [shift, of_apply, ite_eq_right e, mul_zero, zero_mul]

theorem q_iff (q : K) (d : ℕ) [NeZero d] :
    (∃ X Y : Mat K d, X*Y = q • (Y*X) ∧ IsUnit (br X Y)) ↔
      q ≠ 1 ∧ orderOf q ∣ d := by
  rw [orderOf_dvd_iff_pow_eq_one]
  constructor
  · rintro ⟨X,Y,h,u⟩; exact ⟨(q_factors h u).1, q_period h u⟩
  · rintro ⟨hn,hq⟩
    obtain ⟨X,Y,hx,hy,h⟩ := q_witness hq
    exact ⟨X,Y,h,by rw [q_bracket h, unit_scale _ (sub_ne_zero.mpr hn)]; exact hy.mul hx⟩

theorem q_conjugator [NeZero d] (h : X*Y = q • (Y*X)) (u : IsUnit (br X Y)) :
    ∃ G : Mat K d, IsUnit G ∧ G*X = q • (X*G) ∧ G*Y = q • (Y*G) := by
  obtain ⟨_,hy,hx⟩ := q_factors h u
  have e := (isUnit_iff_isUnit_det _).mp hy
  have t : Y⁻¹ * X = q • (X * Y⁻¹) := by
    have k := congrArg (fun M => Y⁻¹ * M * Y⁻¹) h
    rwa [mul_assoc Y⁻¹ (X*Y), mul_assoc X, mul_nonsing_inv _ e, mul_one, mul_smul_comm,
      ← mul_assoc, nonsing_inv_mul _ e, one_mul, smul_mul_assoc] at k
  refine ⟨Y⁻¹*X, (isUnit_nonsing_inv_iff.mpr hy).mul hx, ?_, ?_⟩
  · calc
      _ = q • (X * Y⁻¹) * X := congrArg (· * X) t
      _ = _ := by rw [smul_mul_assoc, mul_assoc]
  · rw [mul_assoc, h, mul_smul_comm, ← mul_assoc, nonsing_inv_mul _ e,
      ← mul_assoc, mul_nonsing_inv _ e]

/-- In the additive normal form, X⁻¹ * [X,Y] * X⁻¹ is itself a commutator. -/
theorem translation_size (h : br X Y = X*X) (u : IsUnit (br X Y)) :
    (d : K) = 0 := by
  have hx := (unit_factors X X).mp (h ▸ u)
  have e := (isUnit_iff_isUnit_det _).mp hx.1
  have t := congrArg (fun M => trace (X⁻¹ * M * X⁻¹)) h
  rw [br, mul_sub, sub_mul, ← mul_assoc X⁻¹ X, nonsing_inv_mul _ e, one_mul,
    mul_assoc X⁻¹ (Y*X), mul_assoc Y, mul_nonsing_inv _ e, mul_one, trace_sub,
    trace_mul_comm Y, sub_self, ← mul_assoc, nonsing_inv_mul _ e, one_mul,
    mul_nonsing_inv _ e, trace_one, Fintype.card_fin] at t
  exact t.symm

theorem translation_word {n : ℕ} (B : Fin n → Mat K d) (Z : Mat K d)
    (h : ∀ i, B i * Z = Z * B i + B i) :
    word B * Z = Z * word B + (n : K) • word B := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word_cons, mul_assoc, ih _ (fun i => h i.succ), mul_add, ← mul_assoc, h,
      add_mul, mul_smul_comm, Nat.cast_succ, add_smul, one_smul, mul_assoc]
    abel

theorem translation_iff (K : Type*) [Field K] (d : ℕ) :
    (∃ X Y : Mat K d, br X Y = X*X ∧ IsUnit (br X Y)) ↔ (d : K) = 0 := by
  constructor
  · rintro ⟨X,Y,h,u⟩; exact translation_size h u
  intro hd
  let X : Mat K d := shift (finRotate d) (fun _ => 1)
  let Z : Mat K d := diagonal (fun i => -(i.val : K))
  have hx : IsUnit X := (shift_unit _ _).mpr (by simp)
  have eq : X * Z = Z * X + X := by
    ext i j
    unfold Z
    rw [mul_diagonal, Matrix.add_apply, diagonal_mul]
    by_cases e : i = (finRotate d) j
    · subst i
      have h : (((finRotate d) j).val : K) = (j.val : K) + 1 := by
        cases d with
        | zero => exact Fin.elim0 j
        | succ n =>
          rw [coe_finRotate]
          split
          · subst j; simpa using hd.symm
          · simp
      simp only [X, shift, of_apply, h]
      ring
    · simp only [X, shift, of_apply, ite_eq_right e, zero_mul, mul_zero, add_zero]
  have hb : br X (Z*X) = X*X := by rw [br, ← mul_assoc, eq, add_mul, add_sub_cancel_left]
  exact ⟨X,Z*X,hb,hb.symm ▸ hx.mul hx⟩

theorem translation_trace {n : ℕ} (B : Fin n → Mat K d) (Z : Mat K d)
    (h : ∀ i, B i * Z = Z * B i + B i) (hn : (n : K) ≠ 0) : trace (word B) = 0 := by
  have e := congrArg Matrix.trace (translation_word B Z h)
  rw [trace_mul_comm, trace_add, trace_smul, smul_eq_mul] at e
  exact (mul_eq_zero.mp (add_left_cancel ((add_zero _).trans e)).symm).resolve_left hn

end GC
