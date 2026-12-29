module

public import Commutators.Observable

/-! The scalar zero-set test as divisibility in the binary polynomial ring. -/
@[expose] public noncomputable section
namespace GC
open MvPolynomial
variable {K : Type*} [Field K] {a b c e f g h i : K}

def formAt {R : Type*} [CommRing R] (φ : K →+* R) (a b c e : K) (x y : R) :=
  φ a * x^2 + φ (b+c) * x*y + φ e * y^2

def binaryPoly (a b c e : K) : MvPolynomial (Fin 2) K :=
  formAt C a b c e (X 0) (X 1)

private theorem leading_dvd [IsAlgClosed K] {R : Type*} [CommRing R]
    (φ : K →+* R) (x y : R) (ha : a ≠ 0) (he : ¬ escape a b c e f g h i) :
    formAt φ a b c e x y ∣ formAt φ f g h i x y ^ 2 := by
  obtain ⟨p,q,hs,hp⟩ := parameters a b c e
  let L (z : K) := φ a * x + φ (b+z)*y
  have hu : IsUnit (φ a) := (isUnit_iff_ne_zero.mpr ha).map φ
  have fac (z w : K) (s : z+w = c-b) (k : z*w = a*e-b*c) :
      L z ∣ formAt φ f g h i x y := by
    have rt : scalarForm f g h i (-(b+z)) a = 0 := by
      by_contra h0
      exact he ⟨_,_,by unfold scalarForm; linear_combination a*z*s - a*k,h0⟩
    have eq := congrArg φ rt
    simp only [scalarForm,map_add,map_mul,map_pow,map_neg,map_zero] at eq
    apply (hu.pow 2).dvd_mul_left.mp
    refine ⟨φ f * (φ a*x-φ (b+z)*y) + φ (g+h)*φ a*y,?_⟩
    simp only [L,formAt,map_add]
    linear_combination y^2*eq
  have dec : L p * L q = φ a * formAt φ a b c e x y := by
    have h1 := congrArg φ (show (b+p)+(b+q) = b+c by linear_combination hs)
    have h2 := congrArg φ (show (b+p)*(b+q) = a*e by linear_combination b*hs + hp)
    rw [map_add] at h1
    rw [map_mul,map_mul] at h2
    unfold L formAt
    linear_combination φ a*x*y*h1 + y^2*h2
  have t := mul_dvd_mul (fac p q hs hp) (fac q p (by rwa [add_comm]) (by rwa [mul_comm]))
  rw [dec,← pow_two] at t
  exact dvd_trans (dvd_mul_left _ _) t

theorem scalar_dvd [IsAlgClosed K] :
    binaryPoly a b c e ∣ binaryPoly f g h i ^ 2 ↔ ¬ escape a b c e f g h i := by
  constructor
  · rintro ⟨P,hP⟩ ⟨x,y,hz,hn⟩
    have ev (a b c e : K) : eval ![x,y] (binaryPoly a b c e) = scalarForm a b c e x y := by
      simp [binaryPoly,formAt,scalarForm]
    have t := congrArg (eval ![x,y]) hP
    rw [map_pow,map_mul,ev,ev,hz,zero_mul] at t
    exact pow_ne_zero 2 hn t
  intro he
  by_cases ha : a ≠ 0
  · exact leading_dvd C (X 0) (X 1) ha he
  obtain rfl := not_ne_iff.mp ha
  by_cases ee : e ≠ 0
  · have flip (a b c e x y : K) : scalarForm a b c e x y = scalarForm e c b a y x := by
      unfold scalarForm; ring
    have no : ¬ escape e c b 0 i h g f := by
      rintro ⟨x,y,k,j⟩
      exact he ⟨y,x,by rw [flip]; exact k,by rw [flip]; exact j⟩
    have rev (a b c e : K) : binaryPoly a b c e = formAt C e c b a (X 1) (X 0) := by
      unfold binaryPoly formAt
      rw [add_comm c b]; ring
    rw [rev,rev f]
    exact leading_dvd C (X 1) (X 0) ee no
  obtain rfl := not_ne_iff.mp ee
  have hz (x y : K) (k : (b+c)*x*y = 0) : scalarForm f g h i x y = 0 :=
    by_contra fun z => he ⟨x,y,by simpa [scalarForm] using k,z⟩
  have h0 : f = 0 := by simpa [scalarForm] using hz 1 0 (by simp)
  have hi : i = 0 := by simpa [scalarForm] using hz 0 1 (by simp)
  subst f i
  by_cases hs : b+c = 0
  · have hh : g+h = 0 := by simpa [scalarForm] using hz 1 1 (by simp [hs])
    simp [binaryPoly,formAt,hh]
  refine dvd_pow ?_ (by decide)
  refine ⟨C ((g+h)/(b+c)),?_⟩
  have eq := congrArg (C (σ:=Fin 2)) (div_mul_cancel₀ (g+h) hs)
  rw [map_mul] at eq
  simp only [binaryPoly,formAt,map_zero,zero_mul,zero_add,add_zero,← eq]
  ring

variable [IsAlgClosed K] {d : ℕ}

theorem diagonal_values (hn : ¬ binaryPoly a b c e ∣ binaryPoly f g h i ^ 2)
    (v : Fin d → K) :
    ∃ A B : Mat K d, quadratic a b c e A B = 0 ∧ quadratic f g h i A B = Matrix.diagonal v := by
  obtain ⟨x,y,hz,hr⟩ := not_not.mp (scalar_dvd.not.mp hn)
  choose w hw using fun j => IsAlgClosed.exists_pow_nat_eq (v j) (show 0 < 2 by decide)
  obtain ⟨A,B,hf,hg⟩ := all_squares hz hr (Matrix.diagonal w)
  refine ⟨A,B,hf,?_⟩
  rw [hg,pow_two,Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun j => by rw [← pow_two,hw])

theorem charpoly_values (hn : ¬ binaryPoly a b c e ∣ binaryPoly f g h i ^ 2)
    (v : Fin d → K) :
    ∃ A B : Mat K d, quadratic a b c e A B = 0 ∧
      (quadratic f g h i A B).charpoly = ∏ j, (Polynomial.X - Polynomial.C (v j)) := by
  obtain ⟨A,B,hf,hg⟩ := diagonal_values hn v
  exact ⟨A,B,hf,by rw [hg,Matrix.charpoly_diagonal]⟩

theorem rank_values (hn : ¬ binaryPoly a b c e ∣ binaryPoly f g h i ^ 2)
    {k : ℕ} (hk : k ≤ d) :
    ∃ A B : Mat K d, quadratic a b c e A B = 0 ∧ (quadratic f g h i A B).rank = k := by
  classical
  obtain ⟨S,_,hc⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset (Fin d)).card by simpa)
  obtain ⟨A,B,hf,hg⟩ := diagonal_values hn (fun j => if j ∈ S then 1 else 0)
  refine ⟨A,B,hf,?_⟩
  rw [hg,Matrix.rank_diagonal,Fintype.card_subtype]
  simpa using hc

end GC
