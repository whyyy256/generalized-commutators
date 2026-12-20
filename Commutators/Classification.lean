module

public import Commutators.Reduction
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Sharp classification when all ordinary brackets are proportional.
The construction uses the additive normal form and Kronecker products. -/
@[expose] public noncomputable section
open Matrix
open scoped Kronecker
namespace GC
variable {K : Type*} [Field K] {n d p : ℕ}

theorem alt_map {R S : Type*} [Ring R] [Ring S] [Algebra K R] [Algebra K S]
    (φ : R →+* S) (A : Fin n → R) : alt K n (φ ∘ A) = φ (alt K n A) := by
  simp only [expansion,word,map_sum,Units.smul_def,map_zsmul,map_list_prod,List.map_ofFn,
    Function.comp_assoc]

private def rightCopy (K : Type*) [Field K] (p d : ℕ) : Mat K d →+* Mat K (p*d) where
  toFun X := reindexRingEquiv K finProdFinEquiv ((1 : Mat K p) ⊗ₖ X)
  map_one' := by rw [one_kronecker_one,map_one]
  map_zero' := by rw [kronecker_zero,map_zero]
  map_mul' X Y := by rw [← map_mul,← mul_kronecker_mul,one_mul]
  map_add' X Y := by rw [kronecker_add,map_add]

private def leftCopy (K : Type*) [Field K] (p d : ℕ) : Mat K p →+* Mat K (p*d) where
  toFun X := reindexRingEquiv K finProdFinEquiv (X ⊗ₖ (1 : Mat K d))
  map_one' := by rw [one_kronecker_one,map_one]
  map_zero' := by rw [zero_kronecker,map_zero]
  map_mul' X Y := by rw [← map_mul,← mul_kronecker_mul,one_mul]
  map_add' X Y := by rw [add_kronecker,map_add]

private theorem cross (X : Mat K p) (Y : Mat K d) :
    Commute (leftCopy K p d X) (rightCopy K p d Y) := by
  unfold Commute SemiconjBy leftCopy rightCopy
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ← map_mul,
    ← mul_kronecker_mul,one_mul,mul_one]

private theorem one_pair (K : Type*) [Field K] (p : ℕ) [CharP K p] :
    ∃ X Y : Mat K p, br X Y = 1 := by
  obtain ⟨X,Y,h,u⟩ := (translation_iff K p).mpr (CharP.cast_eq_zero K p)
  have e := (isUnit_iff_isUnit_det X).mp ((unit_factors _ _).mp (h ▸ u)).1
  have t := congrArg (fun M => X⁻¹ * M * X⁻¹) h
  rw [br, mul_sub, sub_mul, ← mul_assoc X⁻¹ X, nonsing_inv_mul _ e, one_mul,
    mul_assoc X⁻¹ (Y*X), mul_assoc Y, mul_nonsing_inv _ e, mul_one,
    ← mul_assoc, nonsing_inv_mul _ e, one_mul, mul_nonsing_inv _ e] at t
  exact ⟨Y,X⁻¹,t⟩

private def SimpleBrackets (A : Fin n → Mat K d) : Prop :=
  ∀ i j, br (A i) (A j) = 0 ∨ br (A i) (A j) = 1 ∨ br (A i) (A j) = -1

private theorem extend_brackets (X Y : Mat K d) (B : Fin n → Mat K d)
    (P : Mat K d → Prop) (zero : P 0) (e : P (br X Y)) (neg : P (-br X Y))
    (hx : ∀ i, Commute X (B i)) (hy : ∀ i, Commute Y (B i))
    (h : ∀ i j, P (br (B i) (B j))) :
    let A := front X (front Y B)
    ∀ i j, P (br (A i) (A j)) := by
  intro A i j
  have e' : P (br Y X) := by rw [show br Y X = -br X Y by unfold br; abel]; exact neg
  have c {P Q : Mat K d} (t : Commute P Q) : br P Q = 0 := sub_eq_zero.mpr t.eq
  have self (P : Mat K d) : br P P = 0 := sub_self _
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact Eq.mpr (congrArg P (self X)) zero
    | succ j =>
      cases j using Fin.cases
      · exact e
      · exact Eq.mpr (congrArg P (c (hx _))) zero
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact e'
      | succ j =>
        cases j using Fin.cases
        · exact Eq.mpr (congrArg P (self Y)) zero
        · exact Eq.mpr (congrArg P (c (hy _))) zero
    | succ i =>
      cases j using Fin.cases with
      | zero => exact Eq.mpr (congrArg P (c (hx i).symm)) zero
      | succ j =>
        cases j using Fin.cases
        · exact Eq.mpr (congrArg P (c (hy i).symm)) zero
        · exact h i _

private theorem construct (K : Type*) [Field K] (p : ℕ) [CharP K p]
    (hn : n/2 < p) (hd : p^(n/2) ∣ d) :
    ∃ A : Fin n → Mat K d, IsUnit (alt K n A) ∧ SimpleBrackets A := by
  induction n using Nat.twoStepInduction generalizing d with
  | zero => exact ⟨fun _ => 1, by simp [alt_zero], fun i => Fin.elim0 i⟩
  | one => exact ⟨fun _ => 1, by simp [alt_one], fun _ _ => .inl (sub_self _)⟩
  | more n ih _ =>
    rw [show (n+2)/2 = n/2+1 by omega] at hn hd
    obtain ⟨k,rfl⟩ := hd
    rw [pow_succ',mul_assoc]
    let t := p^(n/2)*k
    obtain ⟨A,hu,ha⟩ := ih (d := t) (by omega) (dvd_mul_right _ _)
    obtain ⟨X,Y,e⟩ := one_pair K p
    let L := leftCopy K p t
    let R := rightCopy K p t
    have hb : SimpleBrackets (R ∘ A) := by
      intro i j
      simp only [br,Function.comp_apply,← map_mul,← map_sub]
      change R (br (A i) (A j)) = 0 ∨ R (br (A i) (A j)) = 1 ∨ R (br (A i) (A j)) = -1
      rcases ha i j with h|h|h <;> simp [h]
    have he : br (L X) (L Y) = 1 := by
      simpa [br] using congrArg L e
    have hX (i) : Commute (L X) ((R ∘ A) i) := cross X _
    have hY (i) : Commute (L Y) ((R ∘ A) i) := cross Y _
    refine ⟨_,?_,extend_brackets _ _ _ (fun V => V = 0 ∨ V = 1 ∨ V = -1)
      (.inl rfl) (.inr (.inl he)) (.inr (.inr (congrArg Neg.neg he))) hX hY hb⟩
    have h0 : (↑(n/2+1 : ℕ) : K) ≠ 0 := fun z =>
      (Nat.not_le.mpr hn) (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff K p _).mp z))
    rw [pair_front _ _ _ hX hY,he,one_mul,← Nat.cast_smul_eq_nsmul K,
      unit_scale _ h0,alt_map]
    exact hu.map R

/-- Article 10. In positive size and arity at least four the invertibility
condition rules out the zero bracket space, so containment in a line suffices. -/
theorem line_iff (K : Type*) [Field K] (p : ℕ) [CharP K p] [NeZero p]
    (n d : ℕ) [NeZero d] (hn : 4 ≤ n) :
    (∃ (A : Fin n → Mat K d) (Z : Mat K d), IsUnit (alt K n A) ∧ OnLine A Z) ↔
      n/2 < p ∧ p^(n/2) ∣ d := by
  constructor
  · rintro ⟨A,Z,u,h⟩; exact line_necessary p hn A Z u h
  rintro ⟨h,h'⟩
  obtain ⟨A,u,hA⟩ := construct K p h h'
  refine ⟨A,1,u,?_⟩
  intro i j
  rcases hA i j with e|e|e
  · exact ⟨0,by rw [zero_smul,e]⟩
  · exact ⟨1,by rw [one_smul,e]⟩
  · exact ⟨-1,by rw [neg_smul,one_smul,e]⟩

/-- Article 7, upper bound. At most floor(n/2) ordinary bracket directions
suffice in size 2^floor(n/2). Each bracket even belongs to the signed list. -/
theorem few_brackets (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ∃ (A : Fin n → Mat K (2^(n/2))) (Z : Fin (n/2) → Mat K (2^(n/2))),
      IsUnit (alt K n A) ∧ ∀ i j, br (A i) (A j) = 0 ∨
        ∃ k, br (A i) (A j) = Z k ∨ br (A i) (A j) = -Z k := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨fun _ => 1,fun _ => 1,by simp [alt_zero],fun i => Fin.elim0 i⟩
  | one => exact ⟨fun _ => 1,fun _ => 1,by simp [alt_one],fun _ _ => .inl (sub_self _)⟩
  | more n ih _ =>
    rw [show (n+2)/2 = n/2+1 by omega,pow_succ']
    obtain ⟨A,Z,hu,ha⟩ := ih
    let X : Mat K 2 := !![0,1;0,0]
    let Y : Mat K 2 := !![0,0;1,0]
    have he : IsUnit (br X Y) := by
      rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,det_fin_two]
      simp [br,X,Y]
    let t := 2^(n/2)
    let L := leftCopy K 2 t
    let R := rightCopy K 2 t
    let Z' := front (br (L X) (L Y)) (R ∘ Z)
    let P := fun V => V = 0 ∨ ∃ k, V = Z' k ∨ V = -Z' k
    have hX (i) : Commute (L X) ((R ∘ A) i) := cross X _
    have hY (i) : Commute (L Y) ((R ∘ A) i) := cross Y _
    refine ⟨front (L X) (front (L Y) (R ∘ A)),Z',?_,extend_brackets _ _ _ P
      (.inl rfl) (.inr ⟨0,.inl rfl⟩) (.inr ⟨0,.inr rfl⟩) hX hY ?_⟩
    · have h0 : (↑(n/2+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n/2)
      rw [pair_front _ _ _ hX hY,← Nat.cast_smul_eq_nsmul K,unit_scale _ h0,alt_map]
      exact IsUnit.mul (by simpa [br] using he.map L) (hu.map R)
    intro i j
    have e : br ((R ∘ A) i) ((R ∘ A) j) = R (br (A i) (A j)) := by simp [br]
    rw [e]
    rcases ha i j with h|⟨k,h|h⟩
    · exact .inl (by rw [h,map_zero])
    · exact .inr ⟨k.succ,.inl (by rw [h]; rfl)⟩
    · exact .inr ⟨k.succ,.inr (by rw [h,map_neg]; rfl)⟩

end GC
