module

public import Nematic.Transport

/-!
# Two nonparallel spin probes in an arbitrary translation-invariant minimum
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

namespace Response

open OrderMean MeasureTheory

private theorem two_projections {a b n : C → ℝ} (ha : ∑ i, a i^2 = 1)
    (hb : ∑ i, b i^2 = 1) (hn : ∑ i, n i^2 = 1) :
    (∑ i, a i * n i)^2 + (∑ i, b i * n i)^2 ≤ 1 + |∑ i, a i * b i| := by
  let x := ∑ i, a i * n i
  let y := ∑ i, b i * n i
  let d := ∑ i, a i * b i
  let t := 1 + |d|
  have ht : 0 < t := by unfold t; positivity
  have hc : 2*x*y*d ≤ (x^2+y^2)*|d| := by
    rcases le_total 0 d with h | h
    · rw [abs_of_nonneg h]
      linarith only [mul_nonneg (sq_nonneg (x-y)) h]
    · rw [abs_of_nonpos h]
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x+y)) h]
  have he (i : C) : (x*a i + y*b i - t*n i)^2 =
      x^2*a i^2 + y^2*b i^2 + t^2*n i^2 + (2*x*y)*(a i*b i)
        - (2*t*x)*(a i*n i) - (2*t*y)*(b i*n i) := by ring
  have h : 0 ≤ ∑ i, (x*a i + y*b i - t*n i)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,ha,hb,hn] at h
  change 0 ≤ x^2*1 + y^2*1 + t^2*1 + (2*x*y)*d - (2*t*x)*x - (2*t*y)*y at h
  change x^2+y^2 ≤ t
  apply le_of_mul_le_mul_left _ ht
  unfold t at h ⊢
  linarith only [h,hc]

theorem axis_pair {a b : C → ℝ} (ha : ∑ i, a i^2 = 1) (hb : ∑ i, b i^2 = 1)
    (z : Axes) :
    (2*(1 - |∑ i, a i * b i|))*z.val.1^2 ≤ gainAxis a z + gainAxis b z := by
  rw [gainAxis,gainAxis,cross_sq,cross_sq,ha,hb,z.property.2]
  linarith only [mul_le_mul_of_nonneg_right (two_projections ha hb z.property.2)
    (sq_nonneg z.val.1)]

theorem pair_transport : PairTransport := by
  intro J K hk hl hu ω h
  obtain ⟨_,hs,hU⟩ := transport J K ω hk hl hu h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hx : Expands U := Ultrafilter.of_le _
  obtain ⟨⟨μ,hμ⟩,hw⟩ := hU U hx
  obtain ⟨hw,hi⟩ := hw μ hμ
  refine ⟨hs,⟨U,μ,hx,hμ⟩,?_⟩
  intro s e f he hf a b ha hb
  apply le_trans _ (add_le_add ((hi s e he).2 a).1 ((hi s f hf).2 b).1)
  have := hμ.1
  have integ (u) : Integrable (gainAxis u) μ :=
    (gainAxis_continuous u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_add (integ a) (integ b),bA,hw]
  have hlaw : Integrable (fun z : Axes => (2*(1 - |∑ i, a i * b i|))*z.val.1^2) μ :=
    (show Continuous _ by fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply le_trans _ (integral_mono hlaw ((integ a).add (integ b)) (axis_pair ha hb))
  rw [integral_const_mul]
  exact le_of_eq (by ring)

end Response

end Nematic
