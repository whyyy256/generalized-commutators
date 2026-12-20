module

public import Commutators.Small
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Weyl divisibility by a kernel filtration. We do not assume irreducibility
or even commutation among the Q's. -/
@[expose] public noncomputable section
open Module
namespace GC
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {a p : ℕ} {E Q : End K V}

theorem power_step (h : E*Q = Q*E + 1) (n : ℕ) :
    E^(n+1)*Q = Q*E^(n+1) + (↑(n+1 : ℕ) : K) • E^n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ' _ (n+1), mul_assoc, ih, mul_add, ← mul_assoc, h, add_mul,
      one_mul, mul_assoc, mul_smul_comm, ← pow_succ' E n, Nat.cast_succ (n+1),
      add_smul, one_smul]
    abel

private theorem ladder (h : E*Q = Q*E + 1) (x : V) (hx : E x = 0) (n : ℕ) :
    (E^n) ((Q^n) x) = (n.factorial : K) • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' Q, mul_apply_eq_comp, ← mul_apply_eq_comp, power_step h, LinearMap.add_apply,
      LinearMap.smul_apply, mul_apply_eq_comp, pow_succ' E, mul_apply_eq_comp, ih, map_smul,
      hx, smul_zero, map_zero, zero_add, smul_smul, Nat.factorial_succ, Nat.cast_mul]

variable [CharP K p]

private theorem factorial_nonzero (n : ℕ) (hn : n < p) : (n.factorial : K) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact mul_ne_zero (fun e => (Nat.not_le.mpr hn)
      (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff K p _).mp e))) (ih (by omega))

theorem kernel_layers [FiniteDimensional K V] (h : E*Q = Q*E + 1) (n : ℕ) (hn : n ≤ p) :
    finrank K (LinearMap.ker (E^n)) = n * finrank K E.ker := by
  induction n with
  | zero => simp; ext; simp
  | succ n ih =>
    let U := LinearMap.ker (E^(n+1))
    have le : LinearMap.ker (E^n) ≤ U := by
      intro x hx
      change (E ^ (n+1)) x = 0
      rw [pow_succ', mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]
    have im : U.map (E^n) = E.ker := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ']
        exact hy
      intro hx
      have hf := factorial_nonzero (K:=K) (p:=p) n hn
      have e : (E^n) ((n.factorial : K)⁻¹ • (Q^n) x) = x := by
        rw [map_smul, ladder h x hx, inv_smul_smul₀ hf]
      refine ⟨_, ?_, e⟩
      change (E ^ (n+1)) _ = 0
      rw [pow_succ', mul_apply_eq_comp, e]
      exact hx
    have t := ((E^n).domRestrict U).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, im, LinearMap.ker_domRestrict,
      (Submodule.comapSubtypeEquivOfLe le).finrank_eq, ih (by omega), add_comm, ← Nat.succ_mul] at t
    exact t.symm

def Weyl (D Q : Fin a → End K V) : Prop :=
  (∀ i j, D i * D j = D j * D i) ∧
  (∀ i j, D i * Q j = Q j * D i + if i = j then 1 else 0)

private theorem stable {F G : End K V} (h : F*G = G*F) :
    ∀ x ∈ F.ker, G x ∈ F.ker := by
  intro x hx
  rw [LinearMap.mem_ker, ← mul_apply_eq_comp, h, mul_apply_eq_comp, LinearMap.mem_ker.mp hx, map_zero]

private theorem onQuotient {D Q : Fin a → End K V} (h : Weyl D Q) (U : Submodule K V)
    (hd : ∀ i, U ≤ U.comap (D i)) (hq : ∀ i, U ≤ U.comap (Q i)) :
    Weyl (fun i => U.mapQ U (D i) (hd i)) (fun i => U.mapQ U (Q i) (hq i)) := by
  constructor
  · intro i j
    apply LinearMap.ext; intro x
    obtain ⟨y,rfl⟩ := U.mkQ_surjective x
    exact congrArg (fun f : End K V => U.mkQ (f y)) (h.1 i j)
  intro i j
  apply LinearMap.ext; intro x
  obtain ⟨y,rfl⟩ := U.mkQ_surjective x
  have t := congrArg (fun f : End K V => U.mkQ (f y)) (h.2 i j)
  by_cases e : i = j <;> simp [e, Submodule.mkQ_apply] at t ⊢ <;> exact t

private theorem onKernel {D Q : Fin a → End K V} (h : Weyl D Q) (U : Submodule K V)
    (hd : ∀ i, ∀ x ∈ U, D i x ∈ U) (hq : ∀ i, ∀ x ∈ U, Q i x ∈ U) :
    Weyl (fun i => (D i).restrict (hd i)) (fun i => (Q i).restrict (hq i)) := by
  constructor
  · intro i j; ext x
    exact DFunLike.congr_fun (h.1 i j) x.val
  intro i j; ext x
  have t := DFunLike.congr_fun (h.2 i j) x.val
  by_cases e : i = j <;> simp [e] at t ⊢ <;> exact t

/-- Each step takes an eigenspace for one derivative and then passes to the
quotient by the kernel of its shifted p-th power. Both inductions decrease
the same measure: dimension plus number of pairs. -/
theorem weyl_dvd [IsAlgClosed K] [FiniteDimensional K V] (p : ℕ) [CharP K p] [NeZero p]
    (D Q : Fin a → End K V) (h : Weyl D Q) : p^a ∣ finrank K V := by
  generalize ht : a + finrank K V = t
  induction t using Nat.strong_induction_on generalizing a V with
  | ind t ih =>
    cases a with
    | zero => simp
    | succ a =>
      by_cases hv : finrank K V = 0
      · simp [hv]
      have : Nontrivial V := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hv)
      obtain ⟨μ,hμ⟩ := (D 0).exists_eigenvalue
      let F := D 0 - μ • (1 : End K V)
      have hf : F.ker ≠ ⊥ := by
        rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] at hμ
        exact hμ
      have h₀ : F * Q 0 = Q 0 * F + 1 := by
        simp only [F,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
          h.2 0 0,ite_true]
        abel
      have hd (i) : Commute F (D i) := by
        show F * D i = D i * F
        rw [show F = D 0 - μ • (1 : End K V) from rfl,sub_mul,mul_sub,smul_mul_assoc,
          mul_smul_comm,one_mul,mul_one,h.1]
      have hq (i : Fin a) : Commute F (Q i.succ) := by
        show F * Q i.succ = Q i.succ * F
        simp [F,sub_mul,mul_sub,h.2, (Fin.succ_ne_zero i).symm]
      let U := LinearMap.ker (F^p)
      have hdim : finrank K U = p * finrank K F.ker := kernel_layers h₀ p le_rfl
      have pos : 0 < finrank K U := hdim.symm ▸ Nat.mul_pos (NeZero.pos p)
        (Submodule.one_le_finrank_iff.mpr hf)
      have hq' (i : Fin (a+1)) : Commute (F^p) (Q i) := by
        cases i using Fin.cases with
        | succ i => exact (hq i).pow_left p
        | zero =>
          have t := power_step h₀ (p-1)
          rw [Nat.sub_add_cancel (NeZero.pos p),CharP.cast_eq_zero K p,zero_smul,add_zero] at t
          exact t
      have ht' : Weyl (fun i : Fin a => D i.succ) (fun i => Q i.succ) :=
        ⟨fun i j => h.1 _ _, fun i j => by simpa using h.2 i.succ j.succ⟩
      have r := onKernel ht' F.ker (fun i => stable (hd i.succ).eq)
        (fun i => stable (hq i).eq)
      have s := onQuotient h U (fun i _ hx => stable ((hd i).pow_left p).eq _ hx)
        (fun i _ hx => stable (hq' i).eq _ hx)
      have hdim' := U.finrank_quotient_add_finrank
      have smaller := F.ker.finrank_le
      have hr : p^a ∣ finrank K F.ker := ih _ (by
        show a + finrank K F.ker < t; omega) _ _ r rfl
      have hs : p^(a+1) ∣ finrank K (V ⧸ U) := ih _ (by
        show a+1 + finrank K (V ⧸ U) < t; omega) _ _ s rfl
      rw [← hdim']
      apply dvd_add hs
      rw [hdim, pow_succ']
      exact mul_dvd_mul_left _ hr

/-- Descend the numerical result to any field by mapping entries to its
algebraic closure. Matrix size and the commutation identities are unchanged. -/
theorem weyl_matrix {d : ℕ} (p : ℕ) [CharP K p] [NeZero p]
    (D Q : Fin a → Mat K d) (hd : ∀ i j, D i * D j = D j * D i)
    (hq : ∀ i j, br (D i) (Q j) = if i = j then 1 else 0) :
    p^a ∣ d := by
  let L := AlgebraicClosure K
  let φ : Mat K d →+* End L (Fin d → L) :=
    Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp (algebraMap K L).mapMatrix
  have h : Weyl (φ ∘ D) (φ ∘ Q) := by
    constructor
    · intro i j; simp only [Function.comp_apply, ← map_mul, hd i j]
    intro i j
    have t := congrArg φ (hq i j)
    simp only [br, map_sub, map_mul, apply_ite φ, map_one, map_zero] at t
    exact sub_eq_iff_eq_add'.mp t
  simpa only [finrank_pi, Fintype.card_fin] using weyl_dvd p _ _ h

theorem common_bracket_dvd {d : ℕ} (p : ℕ) [CharP K p] [NeZero p] (ha : 2 ≤ a)
    (P Q : Fin a → Mat K d) (Z : Mat K d) (hu : IsUnit Z)
    (hp : ∀ i j, br (P i) (P j) = 0) (hq : ∀ i j, br (Q i) (Q j) = 0)
    (hb : ∀ i j, br (P i) (Q j) = if i = j then Z else 0) : p^a ∣ d := by
  have other (i : Fin a) : ∃ j : Fin a, i ≠ j := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩,Fin.ne_of_val_ne (show i.val ≠ 1 by omega)⟩
    · exact ⟨⟨0,by omega⟩,Fin.ne_of_val_ne h⟩
  have inv {X : Mat K d} (e : br X Z = 0) : X * Z⁻¹ = Z⁻¹ * X := by
    have t := (Matrix.isUnit_iff_isUnit_det Z).mp hu
    apply hu.mul_left_cancel
    rw [← mul_assoc, ← sub_eq_zero.mp e, mul_assoc, Matrix.mul_nonsing_inv _ t,
      ← mul_assoc, Matrix.mul_nonsing_inv _ t, one_mul, mul_one]
  have ep (i) : P i * Z⁻¹ = Z⁻¹ * P i := by
    obtain ⟨j,hj⟩ := other i
    apply inv
    have t := central_of_cross (hp i j) (show br (P i) (Q j) = 0 by rw [hb,ite_eq_right hj])
    simpa only [hb,ite_true] using t
  have eq (i) : Q i * Z⁻¹ = Z⁻¹ * Q i := by
    obtain ⟨j,hj⟩ := other i
    apply inv
    have t := central_of_cross (show br (Q i) (P j) = 0 by
      exact sub_eq_zero.mpr (sub_eq_zero.mp ((hb j i).trans (ite_eq_right hj.symm))).symm) (hq i j)
    simpa only [hb,ite_true] using t
  apply weyl_matrix p (fun i => Z⁻¹ * P i) Q
  · intro i j
    rw [mul_assoc, ← mul_assoc (P i), ep, mul_assoc, sub_eq_zero.mp (hp i j)]
    rw [mul_assoc (Z⁻¹) (P j), ← mul_assoc (P j), ep, mul_assoc]
  intro i j
  change Z⁻¹ * P i * Q j - Q j * (Z⁻¹ * P i) = _
  rw [mul_assoc, ← mul_assoc (Q j), eq, mul_assoc, ← mul_sub]
  change Z⁻¹ * br (P i) (Q j) = _
  rw [hb]
  split
  · exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Z).mp hu)
  · exact mul_zero _

end GC
