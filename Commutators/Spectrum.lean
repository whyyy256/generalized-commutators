module

public import Commutators.Trace
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Trace

/-! Even alternators on invariant subspaces and the equality of the two
kernel filtrations which determine all Jordan block counts. -/
@[expose] public noncomputable section
open Module LinearMap
namespace GC
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {l : ℕ}

theorem word_intertwine (A : Fin l → End K V) (B : Fin l → End K W) (L : W →ₗ[K] V)
    (h : ∀ i x, A i (L x) = L (B i x)) (x : W) : word A (L x) = L (word B x) := by
  induction l with
  | zero => simp [word]
  | succ l ih =>
    rw [word_cons,word_cons B,mul_apply_eq_comp,mul_apply_eq_comp,
      ih _ (fun i : Fin l => B i.succ) (fun i => h i.succ),h]

theorem alt_intertwine (A : Fin l → End K V) (B : Fin l → End K W) (L : W →ₗ[K] V)
    (h : ∀ i x, A i (L x) = L (B i x)) (x : W) :
    alt K l A (L x) = L (alt K l B x) := by
  simp only [expansion,LinearMap.sum_apply,map_sum,Units.smul_def,
    LinearMap.smul_apply,map_zsmul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [word_intertwine (A ∘ σ) (B ∘ σ) L (fun i => h (σ i))]

variable [CharZero K]

theorem trace_even_end (A : Fin (l+1) → End K V) (hl : Odd l) :
    trace K V (alt K (l+1) A) = 0 := by
  have e := congrArg (trace K V) (right_expansion (K:=K) A)
  rw [hl.neg_one_pow,Units.smul_def,Units.val_neg,Units.val_one,neg_smul,one_smul,map_neg] at e
  have t : -trace K V (alt K (l+1) A) = trace K V (alt K (l+1) A) := by
    refine e.trans ?_
    rw [left_expansion, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => trace_mul_comm K _ _
  exact neg_eq_self.mp t

theorem trace_restricted (A : Fin (l+1) → End K V) (hl : Odd l)
    (U : Submodule K V) (hu : ∀ i, ∀ x ∈ U, A i x ∈ U) :
    ∃ h : ∀ x ∈ U, alt K (l+1) A x ∈ U,
      trace K U ((alt K (l+1) A).restrict h) = 0 := by
  let B := fun i => (A i).restrict (hu i)
  have t := alt_intertwine A B U.subtype (fun _ _ => rfl)
  have h : ∀ x ∈ U, alt K (l+1) A x ∈ U := by
    intro x hx
    change alt K (l+1) A (U.subtype ⟨x,hx⟩) ∈ U
    rw [t]; exact Subtype.property _
  refine ⟨h,?_⟩
  have e : (alt K (l+1) A).restrict h = alt K (l+1) B :=
    LinearMap.ext fun x => Subtype.ext (t x)
  rw [e,trace_even_end B hl]

omit [CharZero K] in
private theorem moves {C X : End K V} (h : C*X = -(X*C)) (r : K) (n : ℕ) :
    ∀ x ∈ C.genEigenspace r n, X x ∈ C.genEigenspace (-r) n := by
  intro x hx
  rw [End.mem_genEigenspace_nat, LinearMap.mem_ker] at hx ⊢
  induction n generalizing x with
  | zero => simpa using congrArg X hx
  | succ n ih =>
    have e : (C - (-r) • (1 : End K V)) * X = -(X * (C-r • 1)) := by
      rw [sub_mul, h, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, neg_smul]
      abel
    rw [pow_succ,mul_apply_eq_comp,← mul_apply_eq_comp _ X x,e,LinearMap.neg_apply,
      mul_apply_eq_comp,map_neg,neg_eq_zero]
    rw [pow_succ,mul_apply_eq_comp] at hx
    exact ih _ hx

variable [FiniteDimensional K V]

omit [CharZero K] in
private theorem layer_trace (C : End K V) (r : K) (n : ℕ)
    (h : ∀ x ∈ C.genEigenspace r n, C x ∈ C.genEigenspace r n) :
    trace K _ (C.restrict h) = r * (finrank K (C.genEigenspace r n) : K) := by
  have e : IsNilpotent (C.restrict h - algebraMap K _ r) := by
    convert C.isNilpotent_restrict_sub_algebraMap r n using 1
    apply LinearMap.ext; intro x; apply Subtype.ext; rfl
  have t := trace_comp_eq_mul_of_commute_of_isNilpotent r (Commute.one_left _) e
  rw [trace_one] at t
  exact t

theorem jordan_layers (A : Fin (l+1) → End K V) (hl : Odd l) (C : End K V)
    (hc : alt K (l+1) A = C) (ha : ∀ i, C * A i = -(A i * C)) (r : K) (n : ℕ) :
    finrank K (C.genEigenspace r n) = finrank K (C.genEigenspace (-r) n) := by
  by_cases hr : r = 0
  · rw [hr,neg_zero]
  let U := C.genEigenspace r n
  let T := C.genEigenspace (-r) n
  have hU : ∀ x ∈ U, C x ∈ U := fun _ hx => End.mapsTo_genEigenspace_of_comm
    (Commute.refl C) _ _ hx
  have hT : ∀ x ∈ T, C x ∈ T := fun _ hx => End.mapsTo_genEigenspace_of_comm
    (Commute.refl C) _ _ hx
  have ht (i) : ∀ x ∈ T, A i x ∈ U := by
    simpa [T,U] using moves (ha i) (-r) n
  let B : Fin (l+1) → End K (U × T) := fun i =>
    (((A i).restrict (ht i)).comp (snd K U T)).prod
      (((A i).restrict (moves (ha i) r n)).comp (fst K U T))
  let L := U.subtype.coprod T.subtype
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ h
    change (x : V) + (y : V) = 0 at h
    have eq := eq_neg_of_add_eq_zero_left h
    have hd : Disjoint U T := C.disjoint_genEigenspace (fun h => hr (neg_eq_self.mp h.symm)) _ _
    have ez := Submodule.disjoint_def.mp hd _ x.property
      (show (x : V) ∈ T by rw [eq]; exact T.neg_mem y.property)
    exact Prod.ext (Subtype.ext ez) (Subtype.ext (by simpa [ez] using h))
  have t := alt_intertwine A B L (by
    intro i x
    change A i ((x.1 : V) + (x.2 : V)) = A i x.2 + A i x.1
    rw [map_add, add_comm])
  rw [hc] at t
  have he : alt K (l+1) B = (C.restrict hU).prodMap (C.restrict hT) := by
    apply LinearMap.ext
    intro x; apply hi
    rw [← t]
    exact map_add C _ _
  have te := trace_even_end B hl
  rw [he,trace_prodMap',layer_trace C r n hU, layer_trace C (-r) n hT,
    neg_mul, ← sub_eq_add_neg] at te
  exact Nat.cast_injective (mul_left_cancel₀ hr (sub_eq_zero.mp te))

/-- Spectra are multisets: a repeated eigenvalue can be taken only up to
its algebraic multiplicity. -/
theorem irreducible_of_no_zero_subsum [IsAlgClosed K] (A : Fin (l+1) → End K V)
    (hl : Odd l) (h : ∀ s : Multiset K, s ≤ (alt K (l+1) A).charpoly.roots →
      s.sum = 0 → s = 0 ∨ s = (alt K (l+1) A).charpoly.roots)
    (U : Submodule K V) (hu : ∀ i, ∀ x ∈ U, A i x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  classical
  obtain ⟨hs,ht⟩ := trace_restricted A hl U hu
  let C := alt K (l+1) A
  let B := C.restrict hs
  have le : B.charpoly.roots ≤ C.charpoly.roots := by
    apply Multiset.le_iff_count.mpr
    intro r
    rw [Polynomial.count_roots,Polynomial.count_roots,← finrank_maxGenEigenspace_eq,
      ← finrank_maxGenEigenspace_eq, ← Submodule.finrank_map_subtype_eq U]
    have e := U.inf_genEigenspace C (k := ⊤) (μ := r) hs
    exact Submodule.finrank_mono (e.symm.le.trans inf_le_right)
  have hc : B.charpoly.roots.card = finrank K U :=
    (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots.symm.trans (charpoly_natDegree _)
  have ts : B.charpoly.roots.sum = 0 :=
    (End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits B.charpoly)).symm.trans ht
  rcases h _ le ts with e|e
  · left; apply Submodule.finrank_eq_zero.mp
    rw [← hc, e]; rfl
  right; apply Submodule.eq_top_of_finrank_eq
  rw [← hc, e, ← (IsAlgClosed.splits C.charpoly).natDegree_eq_card_roots, charpoly_natDegree]

end GC
