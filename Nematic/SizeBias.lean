module

public import Nematic.Visible
public import Nematic.Intensity

/-!
# The same-loop second and third moments control the size of the largest loop
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

namespace Loops

open Response OrderMean MeasureTheory

variable {X : Type} [Fintype X] [Nonempty X] {E : Bonds X} {n : ℕ} {J K β δ ρ : ℝ}

omit [Nonempty X] in
theorem cubic_bound (w : History E n) {t : ℝ} (h : ∀ γ, fraction w γ ≤ t) :
    statistic w 3 ≤ t * statistic w 2 := by
  norm_num only [statistic, show ¬(3:ℕ) = 0 by decide, show ¬(2:ℕ) = 0 by decide, ite_false,
    slicePower, Finset.mul_sum]
  exact Finset.sum_le_sum fun γ _ => by
    rw [show fraction w γ ^ 3 = fraction w γ * fraction w γ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (h γ) (sq_nonneg _)

theorem mixed_bound (w : History E n) (hd : δ < 1) :
    statistic w 3 ≤ δ * statistic w 2 + (1-δ)*reaches w δ := by
  rw [reaches]
  split
  · have hw (γ) : fraction w γ ≤ 1 := by
      rw [← fraction_total w]
      exact Finset.single_le_sum (f:=fraction w) (fun i _ => fraction_nonneg w i)
        (Finset.mem_univ γ)
    have hu : statistic w 2 ≤ 1 := by simpa using above (q:=1) w 1 hw
    linarith only [cubic_bound w hw,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hd.le)]
  next h =>
    push Not at h
    simpa using cubic_bound w (t:=δ) fun γ => (h γ).le

theorem mixed_term (hi : Interior J K) (hb : 0 ≤ β) (E : Bonds X) (hd : δ < 1)
    (n : ℕ) : term E J K β 3 n ≤ δ * term E J K β 2 n +
      (1-δ)*visibleTerm E J K β δ n := by
  unfold term visibleTerm
  rw [mul_left_comm δ,mul_left_comm (1-δ),← mul_add,Finset.mul_sum _ _ δ,
    Finset.mul_sum _ _ (1-δ),← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  rw [mul_left_comm δ,mul_left_comm (1-δ),← mul_add]
  exact mul_le_mul_of_nonneg_left (mixed_bound w hd) (rate_nonneg hi w)

theorem mixed_probability (hi : Interior J K) (hb : 0 ≤ β) (hs : Simple E) (hd : δ < 1) :
    occupation E J K β 3 - δ * occupation E J K β 2 ≤ (1-δ)*chance E J K β δ := by
  have hv := (visible_control hi hb hs δ).1
  have h2 := (term_series hs J K β (q:=2) (Or.inr (Or.inl rfl))).summable
  have h3 := (term_series hs J K β (q:=3) (Or.inr (Or.inr rfl))).summable
  have hz : 0 < ∑' i, term E J K β 0 i := by rw [terms_zero hs]; exact partition_pos ..
  have h := h3.tsum_le_tsum (mixed_term hi hb E hd) ((h2.mul_left _).add (hv.mul_left _))
  rw [Summable.tsum_add (h2.mul_left _) (hv.mul_left _),tsum_mul_left,tsum_mul_left] at h
  rw [sub_le_iff_le_add',occupation,occupation,chance,← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right h hz.le

theorem slice_tail_of_order (h : RefinedThrough (-3/8)) : SliceTail := by
  intro J K hk hl ht W δ ρ hδ hd hr hc
  have hu : J/K < 0 := by linarith
  have hi := interior_of_ratio hk (by linarith : -1 < J/K) hu
  have hw : 1/80 ≤ W := orderFloor_min (by linarith)
  have he : Expands (Ultrafilter.of (atTop : Filter ℕ)) := Ultrafilter.of_le _
  obtain ⟨hT,hL,hω⟩ := loop_identities J K hk hl hu
  have h₀ : 0 < 4/7*Real.sqrt (3*W/8) - δ := by
    by_contra! h₀
    exact hc.not_ge ((mul_nonpos_of_nonneg_of_nonpos (by linarith) h₀).trans
      (mul_nonneg (sub_nonneg.mpr hd.le) hr))
  have hs : ∀ᶠ M : ℕ in atTop, Even (M+3) →
      (1-δ)*ρ < slice J K 3 M - δ*slice J K 2 M := by
    by_contra hh
    rw [eventually_atTop] at hh
    push Not at hh
    choose L hL' hE hf using hh
    obtain ⟨u,ω,_,hwω⟩ := hL L (tendsto_atTop_mono hL' tendsto_id) hE
    obtain ⟨hm,_,huω⟩ := hω _ _ hwω
    obtain ⟨⟨μ,hμ⟩,hcω⟩ := huω _ he
    obtain ⟨hx,_,hy,hj⟩ := hcω μ hμ
    have hb : W ≤ 20*bA ω := by unfold bA; linarith only [h J K hk hl ht ω (Or.inr hm)]
    have hr' := Real.sqrt_le_sqrt (show 3*W/8 ≤ 15/2*bA ω by linarith)
    have hdif : (1-δ)*ρ < 8/35 * (∫ z, z.val.1^3 ∂μ) - δ*(3*bA ω) := by
      have h₁ := mul_le_mul (show 3*W/20 ≤ 3*bA ω by linarith)
        (sub_le_sub (mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 4/7)) (le_refl δ))
        h₀.le (by linarith)
      linarith only [h₁,hj,hc]
    obtain ⟨i,hi⟩ := ((hy.sub (hx.const_mul δ)).eventually (lt_mem_nhds hdif)).exists
    exact hi.not_ge (hf (u i))
  filter_upwards [hs] with M hM hE
  have hx := (hT M).2.2.2 2 (Or.inl rfl)
  have hy := (hT M).2.2.2 3 (Or.inr rfl)
  filter_upwards [(hy.sub (hx.const_mul δ)).eventually (lt_mem_nhds (hM hE)),
    eventually_ge_atTop (0:ℝ)] with β hh hb
  exact lt_of_mul_lt_mul_left (hh.trans_le (mixed_probability hi hb (simple_torus M) hd))
    (sub_nonneg.mpr hd.le)

theorem large_slice_of_tail (h : SliceTail) : LargeSlice := by
  intro J K hk hl ht
  let W := orderFloor (1-4*(1+2*(J/K)))
  have hw : 1/80 ≤ W := orderFloor_min (by linarith)
  have hs : 17/250 ≤ Real.sqrt (3*W/8) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have aux (δ : ℝ) (hd : δ ≤ 3/100) :
      3/1600*(4/7*(17/250) - δ) ≤ 3*W/20*(4/7*Real.sqrt (3*W/8) - δ) := by
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have ha := h J K hk hl ht (3/100) (1/60000) (by norm_num) (by norm_num) (by norm_num)
    (lt_of_lt_of_le (by norm_num) (aux _ le_rfl))
  have hb := h J K hk hl ht (1/64) (1/25000) (by norm_num) (by norm_num) (by norm_num)
    (lt_of_lt_of_le (by norm_num) (aux _ (by norm_num)))
  filter_upwards [ha,hb] with M ha hb hE
  exact (ha hE).and (hb hE)

end Loops
end Nematic
