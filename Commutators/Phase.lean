module

public import Commutators.Weights
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The common-phase theorem for arbitrary complex generalized eigenblocks. -/
@[expose] public noncomputable section
open Module LinearMap
namespace GC
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
variable {l : ℕ}

def phase (r : ℂ) : ℂ := r / (‖r‖ : ℂ)

theorem phase_sign (A : Fin (l+1) → End ℂ V) (C : End ℂ V)
    (hc : alt ℂ (l+1) A = C) (hu : IsUnit C) (q : ℂ)
    (h : ∀ i, ∀ t ∈ roots C, ∀ r ∈ roots C, edge C (A i) t r → phase (r/t) = q) :
    q = (-1 : ℂ)^l := by
  have hn (r) (hr : r ∈ roots C) : r ≠ 0 := by
    rintro rfl
    exact spectrum.zero_notMem ℂ hu (End.hasEigenvalue_iff_mem_spectrum.mp
      ((mem_roots_iff C _).mp hr))
  let w := fun r : ℂ => (‖r‖ : ℂ) / r
  have hw (i) (t) (ht : t ∈ roots C) (r) (hr : r ∈ roots C) (e : edge C (A i) t r) :
      w t = q * w r := by
    rw [← h i t ht r hr e,phase,norm_div,Complex.ofReal_div]
    have er := hn r hr
    have et := hn t ht
    have zr := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr er)
    have zt := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr et)
    unfold w
    field_simp
  refine (spectral_weight C A hc w q hw).resolve_right ?_
  let f := fun r : ℂ => ‖r‖ * (finrank ℂ (C.maxGenEigenspace r) : ℝ)
  obtain ⟨t,ht⟩ := C.exists_eigenvalue
  have hp : 0 < ∑ r ∈ roots C, f r := by
    refine Finset.sum_pos ?_ ⟨t,(mem_roots_iff C t).mpr ht⟩
    intro r hr
    have hne : C.maxGenEigenspace r ≠ ⊥ :=
      ne_bot_of_le_ne_bot ((mem_roots_iff C r).mp hr) End.eigenspace_le_maxGenEigenspace
    exact mul_pos (norm_pos_iff.mpr (hn _ hr))
      (Nat.cast_pos.mpr (Submodule.one_le_finrank_iff.mpr hne))
  have hne := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [Complex.ofReal_sum] at hne
  convert hne using 2
  apply Finset.sum_congr rfl
  intro r hr
  simp only [w,f,Complex.ofReal_mul,Complex.ofReal_natCast,← mul_assoc,div_mul_cancel₀ _ (hn r hr)]

theorem phase_factors (A : Fin (l+1) → End ℂ V) (C : End ℂ V)
    (hc : alt ℂ (l+1) A = C) (hu : IsUnit C) (q : ℂ)
    (qs : Fin (l+1) → List ℂ) (h : ∀ i, factors C (qs i) (A i) = 0)
    (hp : ∀ i, ∀ r ∈ qs i, phase r = q) : q = (-1 : ℂ)^l := by
  apply phase_sign A C hc hu
  intro i t ht r _ he
  have hn : t ≠ 0 := by
    rintro rfl
    exact spectrum.zero_notMem ℂ hu
      (End.hasEigenvalue_iff_mem_spectrum.mp ((mem_roots_iff C _).mp ht))
  obtain ⟨z,hz,rfl⟩ := edge_factors C he _ (h i)
  rw [mul_div_cancel_right₀ z hn,hp i z hz]

theorem reciprocal_obstruction (A : Fin (l+1) → End ℂ V) (C : End ℂ V)
    (hc : alt ℂ (l+1) A = C) (hl : Odd l)
    (h : ∀ i, (2 : ℂ) • (C^2 * A i) - (5 : ℂ) • (C * A i * C) +
      (2 : ℂ) • (A i * C^2) = 0) : ¬ IsUnit C := by
  intro hu
  have e (i) : factors C [2,1/2] (A i) = 0 := by
    apply smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)
    dsimp only
    rw [smul_zero,← h i]
    simp only [factors,diffOp,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,pow_two,mul_assoc]
    module
  have hq := phase_factors A C hc hu 1 (fun _ => [2,1/2]) e (by
    intro i z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> norm_num [phase,norm_div])
  rw [hl.neg_one_pow] at hq
  norm_num at hq

end GC
