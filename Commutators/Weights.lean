module

public import Commutators.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Projection

/-! Weighted traces on the full generalized eigenspace decomposition.
No choice of Jordan chains or diagonalizability is required. -/
@[expose] public noncomputable section
open Module LinearMap
namespace GC
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {l : ℕ}

theorem end_twist (A : Fin (l+1) → End K V) (D : End K V) (q : K)
    (h : ∀ i, A i * D = q • (D * A i)) :
    q * trace K V (D * alt K (l+1) A) =
      (-1 : K)^l * trace K V (D * alt K (l+1) A) := by
  calc
    _ = trace K V (D * ∑ i, cof K A i * A i) := by
      rw [left_expansion, Finset.mul_sum, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [trace_mul_cycle' K D (cof K A i), ← mul_assoc (A i), h, smul_mul_assoc,
        map_smul, smul_eq_mul, mul_assoc]
    _ = _ := by
      rw [← right_expansion, Units.smul_def, mul_smul_comm, map_zsmul,
        ← Int.cast_smul_eq_zsmul K, smul_eq_mul]
      simp

variable [FiniteDimensional K V] [IsAlgClosed K]
variable (C : End K V)

def otherSpaces (r : K) := ⨆ t, ⨆ (_ : t ≠ r), C.maxGenEigenspace t

theorem spectral_complement (r : K) : IsCompl (C.maxGenEigenspace r) (otherSpaces C r) := by
  refine ⟨C.independent_genEigenspace ⊤ r, codisjoint_iff.mpr (top_unique ?_)⟩
  rw [← C.iSup_maxGenEigenspace_eq_top]
  apply iSup_le
  intro t
  by_cases h : t = r
  · rw [h]; exact le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le t h le_rfl)

def spectral (r : K) := Submodule.projection _ _ (spectral_complement C r)

open scoped Classical in
def roots := C.charpoly.roots.toFinset

omit [IsAlgClosed K] in
theorem mem_roots_iff (r : K) : r ∈ roots C ↔ C.HasEigenvalue r := by
  classical
  simp [roots,Polynomial.mem_roots (LinearMap.charpoly_monic C).ne_zero,
    C.hasEigenvalue_iff_isRoot_charpoly]

theorem spectral_sum : ∑ r ∈ roots C, spectral C r = 1 := by
  classical
  apply LinearMap.ext
  intro x
  have hx : x ∈ ⨆ r, C.maxGenEigenspace r := by rw [C.iSup_maxGenEigenspace_eq_top]; trivial
  refine Submodule.iSup_induction C.maxGenEigenspace
    (motive := fun y => (∑ r ∈ roots C, spectral C r) y = (1 : End K V) y) hx ?_ (by simp) ?_
  · intro r x hx
    by_cases hn : C.maxGenEigenspace r = ⊥
    · rw [hn,Submodule.mem_bot] at hx
      simp [hx]
    have hr : r ∈ roots C := by
      rw [mem_roots_iff]
      rw [C.maxGenEigenspace_eq] at hn
      exact End.hasEigenvalue_of_hasGenEigenvalue (End.hasGenEigenvalue_iff.mpr hn)
    rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem r hr]
    · exact Submodule.projection_apply_of_mem_left _ hx
    intro t _ ht
    exact Submodule.projection_apply_of_mem_right (spectral_complement C t)
      (Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem (Ne.symm ht) hx))
  · intro x y hx hy
    rw [map_add,hx,hy,map_add]

omit [IsAlgClosed K] in
private theorem projection_trace {U W : Submodule K V} (h : IsCompl U W)
    (hu : ∀ x ∈ U, C x ∈ U) :
    trace K V (U.projection W h * C) = trace K U (C.restrict hu) := by
  let f := (U.projectionOnto W h).comp C
  change trace K V (U.subtype.comp f) = _
  rw [trace_comp_comm']
  congr 1
  ext x
  exact congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left h (hu x x.property))

theorem spectral_trace (r : K) : trace K V (spectral C r * C) =
    r * (finrank K (C.maxGenEigenspace r) : K) := by
  suffices ∀ (h : IsCompl (C.maxGenEigenspace r) (otherSpaces C r)),
      trace K V ((C.maxGenEigenspace r).projection _ h * C) =
        r * (finrank K (C.maxGenEigenspace r) : K) from this (spectral_complement C r)
  rw [C.maxGenEigenspace_eq]
  intro ht
  have hs := End.mapsTo_genEigenspace_of_comm (Commute.refl C) r
    (C.maxGenEigenspaceIndex r)
  exact (projection_trace C ht (fun _ hx => hs hx)).trans (layer_trace C r _ _)

/-- A generator X has an edge t → r if the corresponding block is nonzero. -/
def edge (X : End K V) (t r : K) :=
  spectral C r * X * spectral C t ≠ 0

theorem weight_rule (X : End K V) (w : K → K) (q : K)
    (h : ∀ t ∈ roots C, ∀ r ∈ roots C, edge C X t r → w t = q * w r) :
    X * (∑ t ∈ roots C, w t • spectral C t) =
    q • ((∑ r ∈ roots C, w r • spectral C r) * X) := by
  let D := ∑ t ∈ roots C, w t • spectral C t
  calc
    _ = (∑ r ∈ roots C, spectral C r) * X * D := by rw [spectral_sum,one_mul]
    _ = q • (D * X * (∑ t ∈ roots C, spectral C t)) := by
      simp only [D,Finset.sum_mul,Finset.mul_sum,Finset.smul_sum]
      refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun r hr => ?_
      rw [mul_smul_comm,smul_mul_assoc,smul_mul_assoc,smul_smul]
      by_cases e : spectral C r * X * spectral C t = 0
      · rw [e,smul_zero,smul_zero]
      rw [h t ht r hr e]
    _ = _ := by rw [spectral_sum,mul_one]

theorem spectral_weight (A : Fin (l+1) → End K V) (hc : alt K (l+1) A = C)
    (w : K → K) (q : K)
    (h : ∀ i, ∀ t ∈ roots C, ∀ r ∈ roots C, edge C (A i) t r → w t = q * w r) :
    q = (-1 : K)^l ∨
      ∑ r ∈ roots C, w r * (r * (finrank K (C.maxGenEigenspace r) : K)) = 0 := by
  have e := end_twist A _ q (fun i => weight_rule C _ w q (h i))
  rw [hc,Finset.sum_mul,map_sum] at e
  simp only [smul_mul_assoc,map_smul,smul_eq_mul,spectral_trace] at e
  exact or_iff_not_imp_left.mpr fun hn =>
    (mul_eq_zero.mp (by rw [sub_mul,e,sub_self] :
      (q - (-1 : K)^l) * (∑ r ∈ roots C, w r * (r *
        (finrank K (C.maxGenEigenspace r) : K))) = 0)).resolve_left (sub_ne_zero.mpr hn)

theorem spectral_mem (t : K) (x : V) : spectral C t x ∈ C.maxGenEigenspace t :=
  ((C.maxGenEigenspace t).projectionOnto _ (spectral_complement C t) x).property

theorem spectral_comm (t : K) : C * spectral C t = spectral C t * C := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ ⨆ r, C.maxGenEigenspace r := by rw [C.iSup_maxGenEigenspace_eq_top]; trivial
  refine Submodule.iSup_induction C.maxGenEigenspace
    (motive := fun y => (C * spectral C t) y = (spectral C t * C) y) hx ?_ (by simp) ?_
  · intro r y hy
    have hcy : C y ∈ C.maxGenEigenspace r :=
      End.mapsTo_genEigenspace_of_comm (Commute.refl C) r ⊤ hy
    rw [mul_apply_eq_comp,mul_apply_eq_comp,spectral]
    by_cases he : r = t
    · subst r
      rw [Submodule.projection_apply_of_mem_left _ hy,Submodule.projection_apply_of_mem_left _ hcy]
    have le : C.maxGenEigenspace r ≤ otherSpaces C t := le_iSup₂_of_le r he le_rfl
    rw [Submodule.projection_apply_of_mem_right _ (le hy),
      Submodule.projection_apply_of_mem_right _ (le hcy),map_zero]
  · intro x y hx hy
    rw [map_add,hx,hy,map_add]

omit [IsAlgClosed K] [FiniteDimensional K V] in
theorem move_general {X : End K V} (q t : K) (h : C*X = q • (X*C))
    {x : V} (hx : x ∈ C.maxGenEigenspace t) : X x ∈ C.maxGenEigenspace (q*t) := by
  obtain ⟨n,hn⟩ := (C.mem_maxGenEigenspace t x).mp hx
  refine (C.mem_maxGenEigenspace _ _).mpr ⟨n,?_⟩
  have e : (C - (q*t) • (1 : End K V)) * X = q • (X * (C-t • 1)) := by
    rw [sub_mul,h,smul_mul_assoc,one_mul,mul_sub,mul_smul_comm,mul_one,smul_sub,smul_smul]
  clear hx
  induction n generalizing x with
  | zero => simpa using congrArg X hn
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at hn
    rw [pow_succ,mul_apply_eq_comp,← mul_apply_eq_comp _ X x,e,LinearMap.smul_apply,
      mul_apply_eq_comp,map_smul,ih hn,smul_zero]

/-- One first-order factor in the commuting left and right multiplications. -/
def diffOp (q : K) (X : End K V) := C*X - q • (X*C)

theorem edge_step (X : End K V) (q : K) {t r : K} (h : edge C X t r) :
    r = q*t ∨ edge C (diffOp C q X) t r := by
  by_cases e : r = q*t
  · exact .inl e
  right
  intro z
  let Y := spectral C r * X * spectral C t
  have hy : C*Y = q • (Y*C) := by
    apply sub_eq_zero.mp
    rw [← show spectral C r * diffOp C q X * spectral C t = C*Y - q • (Y*C) by
      unfold diffOp Y
      rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,← mul_assoc,← spectral_comm,
        mul_assoc C,mul_assoc C,mul_assoc _ (X*C),mul_assoc X C,spectral_comm C t]
      simp only [mul_assoc]]
    exact z
  apply h
  apply LinearMap.ext
  intro x
  have hf : Y x ∈ C.maxGenEigenspace r := spectral_mem C r _
  have hg : Y x ∈ C.maxGenEigenspace (q*t) := by
    have hg := move_general C q t hy (spectral_mem C t x)
    have et : spectral C t (spectral C t x) = spectral C t x :=
      Submodule.projection_apply_of_mem_left _ (spectral_mem C t x)
    simpa only [Y,mul_apply_eq_comp,et] using hg
  exact Submodule.disjoint_def.mp (C.disjoint_genEigenspace e ⊤ ⊤) _ hf hg

def factors : List K → End K V → End K V
  | [], X => X
  | q::qs, X => factors qs (diffOp C q X)

theorem edge_factors {X : End K V} {t r : K} (h : edge C X t r)
    (qs : List K) (z : factors C qs X = 0) : ∃ q ∈ qs, r = q*t := by
  induction qs generalizing X with
  | nil =>
    change X = 0 at z
    exact (h (by simp [z])).elim
  | cons q qs ih =>
    rcases edge_step C X q h with e|e
    · exact ⟨q,List.mem_cons_self,e⟩
    obtain ⟨b,hb,eq⟩ := ih e z
    exact ⟨b,List.mem_cons_of_mem _ hb,eq⟩

end GC
