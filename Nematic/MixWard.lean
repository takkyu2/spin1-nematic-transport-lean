module

public import Nematic.AxisSource

/-!
# Passing one-sided frequency tests through the closed convex hull
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace


open OrderMean SpinKubo

abbrev Dual := Joint Cell →L[ℝ] ℝ

def dual {f : Joint Cell → ℝ} (hc : Continuous f)
    (ha : ∀ x y : Joint Cell, ∀ a b : ℝ, f (a • x + b • y) = a*f x + b*f y) : Dual where
  toFun := f
  map_add' x y := by simpa using ha x y 1 1
  map_smul' a x := by simpa using ha x x a 0
  cont := hc

theorem directional_mix (a : C → ℝ) (x y : Joint Cell) (u v : ℝ) :
    directional (u • x + v • y) a = u*directional x a + v*directional y a := by
  simp only [directional,quadratic,map_add,map_smul,Pi.add_apply,Pi.smul_apply,Complex.add_re,
    Complex.smul_re,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]

def gainTest (a : C → ℝ) : Dual := dual (f:=fun M => directional M a)
  (by unfold directional quadratic; fun_prop) (directional_mix a)

variable {J : ℝ}
def commTest (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (A : Mat) (k : ℕ) (z : Cell) : Dual :=
  dual (f:=fun M => coef (expand A ht hu k) A z (base M))
    ((coef_continuous _ _ _).comp (show Continuous base by unfold base; fun_prop))
    (fun x y => coef_mix _ _ _ (base x) (base y))

def opticalTest (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (a : C → ℝ) (e : Spatial) (j : ℕ) : Dual :=
  ∑ z ∈ cube (2*j+1), curvature e z • commTest ht hu (generator a) (2*j+1) z

theorem opticalTest_apply (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (a : C → ℝ) (e : Spatial)
    (j : ℕ) (M : Joint Cell) (h : TI (base M)) :
    opticalTest ht hu a e j M = optic J (base M) a e j := by
  simp only [opticalTest,_root_.sum_apply,_root_.smul_apply,
    smul_eq_mul,optic,Response.weighted,kernelAt,comm_eq h (expand _ ht hu _)]
  rfl

def upperTest (m : ℕ → Dual) (a : C → ℝ) (c ν : ℝ) (n : ℕ) : Dual :=
  (numerator c ν n).sum (fun j x => x • m j) +
    (∑ j ∈ Finset.range (n+1), upperTerm c j • m j) - denom c ν n • gainTest a

theorem upper_apply (m : ℕ → Dual) (a : C → ℝ) (c ν : ℝ) (n : ℕ) (M : Joint Cell) :
    upperTest m a c ν n M =
      integratePoly (fun j => m j M) (numerator c ν n) + allowance (fun j => m j M) c n -
        denom c ν n * directional M a := by
  simp only [upperTest,Polynomial.sum_def,_root_.sum_apply,
    _root_.smul_apply,_root_.add_apply,_root_.sub_apply,
    smul_eq_mul,integratePoly,allowance]
  rfl

theorem pass_test {T : Set (Joint Cell)} {M : Joint Cell} (h : M ∈ closedConvexHull ℝ T)
    (f : Dual) (hp : ∀ x ∈ T, 0 ≤ f x) : 0 ≤ f M := by
  refine closedConvexHull_min (t:={x | 0 ≤ f x}) (fun x hx => hp x hx) ?_
    (isClosed_le continuous_const f.continuous) h
  intro x hx y hy a b ha hb _
  change 0 ≤ f _
  rw [map_add,map_smul,map_smul]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem from_tests {m : ℕ → ℝ} {f : ℝ → ℝ} {ν r : ℝ} (hg : Growth m) (hf : Fits m f)
    (hν : 0 < ν)
    (h : ∀ c, 0 < c → ∀ n, 0 ≤ integratePoly m (numerator c ν n) +
      allowance m c n - denom c ν n * r) : r ≤ f ν := by
  obtain ⟨c,R,hc,hr⟩ := bounded_allowance hg
  by_contra! hn
  obtain ⟨n,hs⟩ := ((denom_tendsto hc hν).eventually
    (eventually_gt_atTop ((2*R)/(r-f ν)))).exists
  have hl := (div_lt_iff₀ (by linarith : 0 < r-f ν)).mp hs
  have hz := (abs_le.mp (hf c hc ν hν n)).1
  linarith only [h c hc n,hl,hz,hr n]

theorem mixed_ward {ω : State} (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (h : TI ω)
    {M : Joint Cell} (hb : base M = ω) (hm : M ∈ closedConvexHull ℝ (components J 1))
    (a : C → ℝ) {e : Spatial} (he : UnitDir e) (s : Sections J ω) {ν : ℝ} (hν : 0 < ν) :
    directional M a ≤ optical s a e ν := by
  apply from_tests (optic_growth ht hu h a e) (optical_limit ht hu h s a e).1.1 hν
  intro c hc n
  have hd : (fun j => opticalTest ht hu a e j M) = optic J ω a e := by
    subst ω
    exact funext fun j => opticalTest_apply ht hu a e j M h
  rw [← hd,← upper_apply]
  apply pass_test hm
  rintro _ ⟨η,p,v,hη,hp,hv,haxis,rfl⟩
  let z : Axes := ⟨(p,v),hp,hv⟩
  have hbase : base (canonical η p v) = η := by ext w : 1; simp [base,canonical]
  have hq : (fun j => opticalTest ht hu a e j (canonical η p v)) = optic J η a e := by
    funext j
    rw [opticalTest_apply ht hu a e j _ (by rw [hbase]; exact hη.1),hbase]
  obtain ⟨t⟩ := sections_exist hη ht hu
  rw [upper_apply,hq]
  have hw := canonical_ward ht hu hη z haxis a he t hν
  have ha := (abs_le.mp ((optical_limit ht hu hη.1 t a e).1.1 c hc ν hν n)).2
  have hs : directional (canonical η p v) a ≤ optical t a e ν := hw
  linarith only [ha,mul_le_mul_of_nonneg_left hs (denom_pos hc hν n).le]

end Nematic.Response
