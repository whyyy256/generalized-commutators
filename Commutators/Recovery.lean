module

public import Commutators.Small
public import Commutators.Completion

/-! Recovering the span of three 2×2 matrices. We use three times
the normal in the article so no division enters the polynomial identity. -/
@[expose] public noncomputable section
open Matrix Module
namespace GC
variable {K : Type*} [Field K]

def normal (C : Mat K 2) : Mat K 2 := (2 * trace C) • (1 : Mat K 2) - (3 : K) • C

theorem normal_trace (C : Mat K 2) : trace (normal C) = trace C := by
  simp only [normal, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast; ring

theorem normal_ne [NeZero (3 : K)] {C : Mat K 2} (h : C ≠ 0) : normal C ≠ 0 := by
  intro e
  have t := normal_trace C
  rw [e, trace_zero] at t
  rw [normal, ← t, mul_zero, zero_smul, zero_sub, neg_eq_zero, smul_eq_zero] at e
  exact h (e.resolve_left (NeZero.ne _))

set_option maxHeartbeats 800000 in
theorem normal_orthogonal (A : Fin 3 → Mat K 2) (i : Fin 3) :
    trace (normal (alt K 3 A) * A i) = 0 := by
  rw [normal, sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc, trace_sub, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, alt_three]
  fin_cases i <;> simp [br, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem recover_span [NeZero (3 : K)] (A : Fin 3 → Mat K 2) (h : alt K 3 A ≠ 0)
    (X : Mat K 2) :
    X ∈ Submodule.span K (Set.range A) ↔
      3 * trace (alt K 3 A * X) = 2 * trace (alt K 3 A) * trace X := by
  let f := pairing (normal (alt K 3 A))
  have hf : f ≠ 0 := fun e => normal_ne h (pair_injective (e.trans (map_zero pairing).symm))
  have e : Submodule.span K (Set.range A) = f.ker := by
    have le : Submodule.span K (Set.range A) ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact normal_orthogonal A i
    apply Submodule.eq_of_le_of_finrank_eq le
    have t := f.finrank_range_add_finrank_ker
    have low := Submodule.finrank_mono le
    have pos : 1 ≤ finrank K f.range :=
      Submodule.one_le_finrank_iff.mpr (fun hz => hf (LinearMap.range_eq_bot.mp hz))
    simp only [Mat, finrank_matrix, Fintype.card_fin, finrank_self] at t
    rw [finrank_span_eq_card (independent h), Fintype.card_fin] at low ⊢
    exact le_antisymm low (Nat.le_of_add_le_add_left ((Nat.add_le_add_right pos _).trans t.le))
  rw [e,LinearMap.mem_ker]
  unfold f
  rw [pair_apply,normal,sub_mul,smul_mul_assoc,one_mul,smul_mul_assoc,trace_sub,trace_smul,
    trace_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero,eq_comm]

end GC
