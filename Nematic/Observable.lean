module

public import Nematic.Visible
public import Nematic.Intensity
public import Nematic.Transport

/-!
# Unconditional observable consequences of a Bragg bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

open Response OrderMean

namespace Loops

variable {J K A B : ℝ}

def Both (J K A B : ℝ) :=
  ∀ L ω, Sequence J K L ω → ∃ x y : ℝ,
    Tendsto (slice J K 2 ∘ L) atTop (𝓝 x) ∧ A ≤ x ∧
    Tendsto (slice J K 3 ∘ L) atTop (𝓝 y) ∧ B ≤ y ∧
    ∀ (s : Sections (J/K) ω) (e : Spatial), UnitDir e →
      ∀ a : C → ℝ, (∑ i, a i^2) = 1 → 10*x ≤ 3*drude s a e

theorem both_of_bragg (hk : 0 < K) (hl : -1/2 ≤ J/K) (hu : J/K < 0)
    {W : ℝ} (hw : 0 ≤ W) (h : ∀ ω, Bulk J K ω ∨ Minimizes J K ω → W ≤ bragg ω) :
    Both J K (3*W/20) (8/35 * (3*W/8 * Real.sqrt (3*W/8))) := by
  intro L ω hs
  have he : Expands (Ultrafilter.of (atTop : Filter ℕ)) := Ultrafilter.of_le _
  obtain ⟨hm,hr,hx⟩ := (loop_identities J K hk hl hu).2.2 L ω hs
  obtain ⟨⟨μ,hμ⟩,hc⟩ := hx _ he
  obtain ⟨hx,_,hy,hj⟩ := hc μ hμ
  have hb := h ω (Or.inr hm)
  refine ⟨_,_,hx,?_,hy,?_,?_⟩
  · unfold bA
    linarith
  · have hh : 3*W/8 ≤ 15/2*bA ω := by unfold bA; linarith
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul hh (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg _) (by linarith)).trans hj)
      (by norm_num)
  intro s e hd a ha
  have hD := (transport J K ω hk hl hu (Or.inr hm)).2.2 _ he
  linarith only [(((hD.2 μ hμ).2 s e hd).2 a).2 hr ha]

/-- Quantifiers over the even side lengths do not require a preselected
converging subsequence. Any violating sequence would have a further
subsequence with the asserted limits. -/
theorem large_slices (hk : 0 < K) (hl : -1/2 ≤ J/K) (hu : J/K < 0)
    (h : Both J K A B) {a b : ℝ} (ha : a < A) (hb : b < B) :
    ∀ᶠ M : ℕ in atTop, Even (M+3) → a < slice J K 2 M ∧ b < slice J K 3 M := by
  by_contra hh
  rw [eventually_atTop] at hh
  push Not at hh
  choose L hL hE hf using hh
  have ht : Tendsto L atTop atTop := tendsto_atTop_mono hL tendsto_id
  obtain ⟨u,ω,_,hs⟩ := (loop_identities J K hk hl hu).2.1 L ht hE
  obtain ⟨x,y,hx,hs,hy,ht,_⟩ := h _ _ hs
  obtain ⟨n,h₁,h₂⟩ := ((hx.eventually (lt_mem_nhds (ha.trans_le hs))).and
    (hy.eventually (lt_mem_nhds (hb.trans_le ht)))).exists
  have h₂' : b < slice J K 3 (L (u n)) := h₂
  have h₁' : a < slice J K 2 (L (u n)) := h₁
  specialize hf (u n)
  grind

theorem chance_on_even (hk : 0 < K) (hl : -1/2 ≤ J/K) (hu : J/K < 0)
    (h : Both J K A B) {δ ρ : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hr : δ + (1-δ)*ρ < A ∨ δ^2 + (1-δ^2)*ρ < B) :
    ∀ᶠ M : ℕ in atTop, Even (M+3) →
      ∀ᶠ β : ℝ in atTop, ρ < chance (torus M).edges J K β δ := by
  have hi := interior_of_ratio hk (by linarith : -1 < J/K) hu
  have hc := (loop_identities J K hk hl hu).1
  rcases hr with h2|h3
  · filter_upwards [large_slices hk hl hu h h2 (show B-1 < B by linarith)] with M hM hE
    have hl := (hc M).2.2.2 2 (Or.inl rfl)
    filter_upwards [hl.eventually (lt_mem_nhds (hM hE).1),eventually_ge_atTop (0:ℝ)] with β hx hb
    have hz := (visible_control hi hb (simple_torus M) δ).2.2.2 1 (Or.inr (Or.inl rfl))
    rw [pow_one] at hz
    by_contra! hn
    exact hx.not_ge (hz.trans (add_le_add_right (mul_le_mul_of_nonneg_left hn (by linarith)) _))
  · filter_upwards [large_slices hk hl hu h (show A-1 < A by linarith) h3] with M hM hE
    have hl := (hc M).2.2.2 3 (Or.inr rfl)
    filter_upwards [hl.eventually (lt_mem_nhds (hM hE).2),eventually_ge_atTop (0:ℝ)] with β hx hb
    have hz := (visible_control hi hb (simple_torus M) δ).2.2.2 2 (Or.inr (Or.inr rfl))
    by_contra! hn
    have hd2 : 0 ≤ 1-δ^2 := by nlinarith
    exact hx.not_ge (hz.trans (add_le_add_right (mul_le_mul_of_nonneg_left hn hd2) _))

theorem observable_of_bragg {u : ℝ} (hu : u ≤ -3/8) (h : RefinedThrough u) :
    ObservableThrough u := by
  intro J K hk hl ht s W A B
  have hj : J/K < 0 := by linarith
  have hs : 0 ≤ s := by unfold s; linarith
  have hw : 1/80 ≤ W := orderFloor_min hs
  have hh : ∀ ω, Bulk J K ω ∨ Minimizes J K ω → W ≤ bragg ω := h J K hk hl ht
  have hc := both_of_bragg hk hl hj (by linarith : 0 ≤ W) hh
  refine ⟨hw,?_,hc,?_⟩
  · intro ω hω
    have he : Expands (Ultrafilter.of (atTop : Filter ℕ)) := Ultrafilter.of_le _
    obtain ⟨_,hn,hx⟩ := transport J K ω hk hl hj hω
    obtain ⟨⟨μ,hμ⟩,hD⟩ := hx _ he
    have hW : W ≤ 20*bA ω := by unfold bA; linarith [hh ω hω]
    refine ⟨hn,fun t e hd => ?_⟩
    obtain ⟨ha,hb⟩ := (hD μ hμ).2 t e hd
    exact ⟨by linarith,fun h a hs => by linarith [(hb a).2 h hs]⟩
  intro δ hd he
  refine ⟨?_,fun ρ hr => chance_on_even hk hl hj hc hd he hr⟩
  intro M β hb
  have hi := interior_of_ratio hk (by linarith : -1 < J/K) hj
  obtain ⟨h₀,h₁,h₂,_⟩ := visible_control hi hb (simple_torus M) δ
  exact ⟨h₀,h₁,h₂⟩

end Loops
end Nematic
