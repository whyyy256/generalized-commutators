module

public import Commutators.Basic

/-! Twisted trace identities. Rigidity requires nonvanishing of the matrix size in the base field. -/
@[expose] public noncomputable section
open Matrix
namespace GC
variable {K : Type*} [Field K] {d l m s : ℕ} {q : K}

theorem trace_twist (A : Fin (l+1) → Mat K d) (D : Mat K d)
    (h : ∀ i, A i * D = q • (D * A i)) :
    q * trace (D * alt K (l+1) A) = (-1 : K)^l * trace (D * alt K (l+1) A) := by
  calc
    _ = trace (D * ∑ i, cof K A i * A i) := by
      rw [left_expansion, Finset.mul_sum, Finset.mul_sum, trace_sum, trace_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [trace_mul_cycle' D (cof K A i), ← mul_assoc (A i), h, smul_mul_assoc,
        trace_smul, smul_eq_mul, mul_assoc]
    _ = _ := by
      rw [← right_expansion, Units.smul_def, mul_smul_comm, trace_smul,
        ← Int.cast_smul_eq_zsmul K, smul_eq_mul]
      simp

theorem trace_even [NeZero (2 : K)] (A : Fin (l+1) → Mat K d) (hl : Odd l) :
    trace (alt K (l+1) A) = 0 := by
  have h := trace_twist (q := 1) A 1 (by simp)
  rw [hl.neg_one_pow] at h
  simp only [one_mul, neg_mul] at h
  exact (mul_eq_zero.mp (show (2 : K) * trace (alt K (l+1) A) = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left (NeZero.ne _)

theorem conjugation_sign (A : Fin (l+1) → Mat K d) (hd : (d : K) ≠ 0)
    (hu : IsUnit (alt K (l+1) A))
    (h : ∀ i, alt K (l+1) A * A i = q • (A i * alt K (l+1) A)) :
    q = (-1 : K)^l := by
  let C := alt K (l+1) A
  have hu' := (Matrix.isUnit_iff_isUnit_det C).mp hu
  have e := trace_twist (q := q) A C⁻¹ (by
    intro i
    have t := congrArg (fun M => C⁻¹ * M * C⁻¹) (h i)
    change C⁻¹ * (C * A i) * C⁻¹ = C⁻¹ * (q • (A i * C)) * C⁻¹ at t
    rwa [← mul_assoc, nonsing_inv_mul C hu', one_mul, mul_smul_comm, smul_mul_assoc,
      mul_assoc C⁻¹ (A i * C), mul_assoc (A i), mul_nonsing_inv C hu', mul_one] at t)
  change q * trace (C⁻¹ * C) = _ * trace (C⁻¹ * C) at e
  rw [nonsing_inv_mul C hu', trace_one, Fintype.card_fin] at e
  exact mul_right_cancel₀ hd e

/-- The general system has independent coefficients for each ordered word. -/
def form (A : Fin l → Mat K d) (c : (Fin m → Fin l) → K) : Mat K d :=
  ∑ w, c w • word (A ∘ w)

def Solution (c : Fin s → (Fin m → Fin l) → K) (A : Fin l → Mat K d) : Prop :=
  IsUnit (alt K l A) ∧ ∀ i, form A (c i) = 0

theorem word_twist (B : Fin m → Mat K d) (G : Mat K d)
    (h : ∀ i, G * B i = q • (B i * G)) :
    G * word B = q ^ m • (word B * G) := by
  induction m with
  | zero => simp [word]
  | succ n ih =>
    rw [word_cons, ← mul_assoc, h, smul_mul_assoc, mul_assoc, ih _ (fun i => h i.succ),
      mul_smul_comm, smul_smul, pow_succ', mul_assoc]

theorem form_twist (A : Fin l → Mat K d) (G : Mat K d)
    (h : ∀ i, G * A i = q • (A i * G)) (c : (Fin m → Fin l) → K) :
    G * form A c = q ^ m • (form A c * G) := by
  simp only [form, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun w _ => by
    rw [mul_smul_comm, word_twist (A ∘ w) G (fun i => h (w i)), smul_mul_assoc, smul_comm]

theorem trace_of_twist {G M : Mat K d} (hg : IsUnit G) (hq : q ≠ 1)
    (h : G * M = q • (M * G)) : trace M = 0 := by
  have e := (isUnit_iff_isUnit_det G).mp hg
  have t := congrArg (fun X => trace (X * G⁻¹)) h
  rw [trace_mul_cycle, nonsing_inv_mul G e, one_mul, smul_mul_assoc,
    mul_assoc, mul_nonsing_inv G e, mul_one, trace_smul, smul_eq_mul] at t
  exact (mul_eq_zero.mp (show (q-1) * trace M = 0 by
    rw [sub_mul, one_mul, sub_eq_zero]; exact t.symm)).resolve_left (sub_ne_zero.mpr hq)

theorem form_traceless {A : Fin l → Mat K d} {G : Mat K d} (hg : IsUnit G)
    (h : ∀ i, G * A i = q • (A i * G)) (hq : q ^ m ≠ 1)
    (c : (Fin m → Fin l) → K) : trace (form A c) = 0 :=
  trace_of_twist hg hq (form_twist A G h c)

end GC
