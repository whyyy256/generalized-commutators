module

public import Commutators.Singular

/-! A non-scalar projective step at length m forces every word of
that length to have zero trace, even when the roots are inseparable. -/
@[expose] public noncomputable section
open Matrix
namespace GC
variable {K : Type*} [Field K] {a b c e p q : K} {m d : ℕ} {A B : Mat K d}

private theorem translate_pair (h : br A B = A*A) (u : IsUnit (br A B)) :
    ∃ Z, A*Z = Z*A + A ∧ B*Z = Z*B + B := by
  have hu := ((unit_factors _ _).mp (h ▸ u)).1
  have t := (isUnit_iff_isUnit_det _).mp hu
  let Z := B * A⁻¹
  have e : Z*A = B := by rw [show Z = B*A⁻¹ from rfl,mul_assoc,nonsing_inv_mul _ t,mul_one]
  have f : A*Z = Z*A + A := by
    apply hu.mul_right_cancel
    rw [mul_assoc,e,add_mul,add_comm (B*A),← sub_eq_iff_eq_add]
    exact h
  refine ⟨Z,f,?_⟩
  conv => lhs; rw [← e,mul_assoc,f,mul_add]
  rw [e]

private theorem repeated_translate [NeZero d]
    (hs : p+p = c-b) (hp : p*p = a*e-b*c) (h0 : p ≠ 0)
    (h : quadratic a b c e A B = 0) (u : IsUnit (br A B)) :
    ∃ Z, A*Z = Z*A + A ∧ B*Z = Z*B + B := by
  let t := b+p
  have ht : t*t = a*e := by unfold t; linear_combination hp + b * hs
  have rel : a • (A*A) + t • (A*B) + t • (B*A) + e • (B*B) = p • br A B := by
    rw [← sub_eq_zero,← h]
    unfold quadratic t br
    match_scalars <;> first | linear_combination hs | ring
  by_cases ha : a = 0
  · subst a
    have tz : t = 0 := by simpa using ht
    rw [tz,zero_smul,zero_smul,zero_smul,zero_add,zero_add,zero_add] at rel
    have he : e ≠ 0 := fun he => ((unit_scale _ h0).mpr u).ne_zero (by rw [← rel,he,zero_smul])
    let Y := -(p/e) • A
    have hn : p/e ≠ 0 := div_ne_zero h0 he
    have hy : br B Y = (p/e) • br A B := by
      simp only [Y,br,mul_smul_comm,smul_mul_assoc]; module
    have hx : br B Y = B*B := by
      rw [hy,div_eq_inv_mul,← smul_smul,← rel,inv_smul_smul₀ he]
    obtain ⟨Z,hb,hy'⟩ := translate_pair hx (by rw [hy,unit_scale _ hn]; exact u)
    refine ⟨Z,?_,hb⟩
    apply smul_right_injective _ (neg_ne_zero.mpr hn)
    simpa only [Y,smul_mul_assoc,mul_smul_comm,smul_add] using hy'
  let X := a • A + t • B
  have hx : br X (p • B) = (a*p) • br A B := by
    simp only [X,br,mul_smul_comm,smul_mul_assoc,add_mul,mul_add]
    module
  have hx' : br X (p • B) = X*X := by
    rw [hx,← smul_smul,← rel]
    simp only [X,mul_smul_comm,smul_mul_assoc,add_mul,mul_add]
    match_scalars <;> first | linear_combination -ht | ring
  obtain ⟨Z,hz,hb⟩ := translate_pair hx' (by rw [hx,unit_scale _ (mul_ne_zero ha h0)]; exact u)
  have hb' : B*Z = Z*B + B := by
    apply smul_right_injective _ h0
    simpa only [smul_mul_assoc,mul_smul_comm,smul_add] using hb
  refine ⟨Z,?_,hb'⟩
  apply smul_right_injective _ ha
  simp only [X,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hb',smul_add] at hz ⊢
  exact add_right_cancel (b := t • (Z*B) + t • B) (hz.trans (by abel))

private theorem split_trace [IsAlgClosed K] [NeZero d] (hK : a*e-b*c ≠ 0)
    (h : quadratic a b c e A B = 0) (u : IsUnit (br A B))
    (H : ¬ Scalar (step a b c e ^ m)) (W : Fin m → Mat K d)
    (hw : ∀ i, W i = A ∨ W i = B) : trace (word W) = 0 := by
  obtain ⟨p,q,hs,hp⟩ := parameters a b c e
  have ht : (step a b c e - p • 1) * step a b c e = q • (step a b c e - p • 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [step, Matrix.mul_apply,Fin.sum_univ_two, Matrix.one_apply] <;>
      first | linear_combination hp - c * hs | linear_combination -e * hs |
        linear_combination a * hs | linear_combination hp + b * hs
  by_cases he : p = q
  · subst q
    obtain ⟨Z,hA,hB⟩ := repeated_translate hs hp (fun z => hK (by rw [← hp,z,zero_mul])) h u
    refine translation_trace W Z (fun i => ?_) (fun hm => H (scalar_power ht m rfl fun _ => hm))
    rcases hw i with f|f <;> rw [f] <;> assumption
  obtain ⟨G,hg,_,hA,hB⟩ := quadratic_conjugator hs hp he h u
  have hn : (p/q)^m ≠ 1 := by
    intro f
    have hq : q ≠ 0 := fun z => hK (by rw [← hp,z,mul_zero])
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hq)] at f
    exact H (scalar_power ht m f (fun e => (he e).elim))
  refine trace_of_twist hg hn (word_twist W G fun i => ?_)
  rcases hw i with f|f <;> rw [f] <;> assumption

theorem binary_word_trace [NeZero d] (hK : a*e-b*c ≠ 0)
    (h : quadratic a b c e A B = 0) (u : IsUnit (br A B))
    (H : ¬ Scalar (step a b c e ^ m)) (W : Fin m → Mat K d)
    (hw : ∀ i, W i = A ∨ W i = B) : trace (word W) = 0 := by
  let L := AlgebraicClosure K
  let f := algebraMap K L
  let φ : Mat K d →+* Mat L d := f.mapMatrix
  have sm (r : K) (M : Mat K d) : φ (r • M) = f r • φ M := by ext; simp [φ]
  have hh : quadratic (f a) (f b) (f c) (f e) (φ A) (φ B) = 0 := by
    simpa only [quadratic,map_add,map_mul,sm,map_zero] using congrArg φ h
  have uh : IsUnit (br (φ A) (φ B)) := by simpa only [br,map_sub,map_mul] using u.map φ
  have hk : f a*f e - f b*f c ≠ 0 := by
    rw [← map_mul,← map_mul,← map_sub]; exact (map_ne_zero_iff f f.injective).mpr hK
  have ht : f.mapMatrix (step a b c e) = step (f a) (f b) (f c) (f e) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [step]
  have hs : ¬ Scalar (step (f a) (f b) (f c) (f e) ^ m) := by
    rintro ⟨z,hz⟩
    rw [← ht,← map_pow] at hz
    let S := step a b c e ^ m
    have hz' : f (S 0 0) = z := by simpa [S] using congrArg (fun M => M 0 0) hz
    apply H
    refine ⟨S 0 0,?_⟩
    apply Matrix.map_injective f.injective
    change f.mapMatrix S = _
    rw [show f.mapMatrix S = _ from hz,← hz']
    ext i j; by_cases he : i = j <;> simp [he]
  have hw' (i) : (φ ∘ W) i = φ A ∨ (φ ∘ W) i = φ B := by
    rcases hw i with e|e <;> simp [e]
  have t := split_trace hk hh uh hs _ hw'
  have e : word (φ ∘ W) = φ (word W) := by simp [word,map_list_prod,List.map_ofFn]
  rw [e] at t
  apply f.injective
  simpa [Matrix.trace,φ,map_sum] using t

theorem binary_traces [NeZero d] (hK : a*e-b*c ≠ 0)
    (h : quadratic a b c e A B = 0) (u : IsUnit (br A B)) :
    trace A = 0 ∧ trace B = 0 := by
  have hn : ¬ Scalar (step a b c e ^ 1) := by
    rw [pow_one]
    have ne : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) := by
      rintro ⟨rfl,rfl,rfl,rfl⟩; simp at hK
    have he := (binary_iff (d := d) ne).mp ⟨A,B,h,u⟩
    simp only [hK,↓reduceIte] at he
    exact he.1
  constructor
  · simpa [word] using binary_word_trace hK h u hn (fun _ => A) (fun _ => .inl rfl)
  · simpa [word] using binary_word_trace hK h u hn (fun _ => B) (fun _ => .inr rfl)

theorem independent_four [NeZero d] (u : IsUnit (br A B)) (hd : Odd d)
    (ht : ¬ (trace A = 0 ∧ trace B = 0)) :
    LinearIndependent K ![A^2,A*B,B*A,B^2] := by
  apply Fintype.linearIndependent_iff.mpr
  intro f h i
  have e : quadratic (f 0) (f 1) (f 2) (f 3) A B = 0 := by
    simpa [quadratic,Fin.sum_univ_succ,pow_two,add_assoc] using h
  by_cases hs : f 0 * f 3 - f 1 * f 2 = 0
  · by_contra hi
    have ne : ¬ (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0) := by
      rintro ⟨h₀,h₁,h₂,h₃⟩
      apply hi
      fin_cases i <;> assumption
    exact Nat.not_even_iff_odd.mpr hd ((singular_iff hs ne).mp ⟨A,B,e,u⟩).2
  exact (ht (binary_traces hs e u)).elim

end GC
