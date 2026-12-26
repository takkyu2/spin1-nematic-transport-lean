module

public import Nematic.LoopTheorem

/-!
# Probability of occupying a macroscopic fraction at time zero
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

namespace Loops

variable {X : Type} [Fintype X] {E : Bonds X} {n : ℕ} {J K β δ : ℝ} {q : ℕ}

theorem reaches_range (w : History E n) (δ : ℝ) :
    0 ≤ reaches w δ ∧ reaches w δ ≤ 1 := by
  unfold reaches
  split <;> norm_num

theorem above [Nonempty X] (w : History E n) (t : ℝ)
    (h : ∀ γ, fraction w γ ≤ t) : statistic w (q+1) ≤ t^q := by
  rw [statistic,ite_eq_right (Nat.succ_ne_zero q),slicePower]
  calc
    _ ≤ ∑ γ, t^q * fraction w γ := Finset.sum_le_sum fun γ _ => by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (fraction_nonneg w γ) (h γ) q)
        (fraction_nonneg w γ)
    _ = _ := by rw [← Finset.mul_sum,fraction_total,mul_one]

theorem dominates [Nonempty X] (w : History E n) (δ : ℝ) (q : ℕ) :
    statistic w (q+1) ≤ δ^q * statistic w 0 + (1-δ^q)*reaches w δ := by
  have hu : statistic w (q+1) ≤ 1 := by
    have hw (γ) : fraction w γ ≤ 1 := by
      rw [← fraction_total w]
      exact Finset.single_le_sum (f:=fraction w) (fun i _ => fraction_nonneg w i)
        (Finset.mem_univ γ)
    simpa using above (q:=q) w 1 hw
  have ho : statistic w 0 = 1 := by simp [statistic]
  rw [ho,reaches]
  split
  · linarith only [hu]
  next h =>
    push Not at h
    simpa using above (q:=q) w δ fun γ => (h γ).le

theorem rate_nonneg (hi : Interior J K) (w : History E n) :
    0 ≤ productRate J K w * 3^Fintype.card (Loop w) := by
  have hh : 0 ≤ productRate J K w := Finset.prod_nonneg fun t _ =>
    by unfold intensity; split; exact hi.1.le; exact hi.2.le
  positivity

theorem visible_range (hi : Interior J K) (hb : 0 ≤ β) (E : Bonds X) (δ : ℝ) (n : ℕ) :
    0 ≤ visibleTerm E J K β δ n ∧ visibleTerm E J K β δ n ≤ term E J K β 0 n := by
  unfold visibleTerm term
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
      mul_nonneg (rate_nonneg hi w) (reaches_range w δ).1)
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (by simpa [statistic] using (reaches_range w δ).2)
      (rate_nonneg hi w)) (by positivity)

theorem visible_dom [Nonempty X] (hi : Interior J K) (hb : 0 ≤ β) (E : Bonds X)
    (δ : ℝ) (q n : ℕ) :
    term E J K β (q+1) n ≤ δ^q * term E J K β 0 n +
      (1-δ^q)*visibleTerm E J K β δ n := by
  unfold term visibleTerm
  rw [mul_left_comm (δ^q),mul_left_comm (1-δ^q),← mul_add,Finset.mul_sum _ _ (δ^q),Finset.mul_sum _ _ (1-δ^q),
    ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  rw [mul_left_comm (δ^q),mul_left_comm (1-δ^q),← mul_add]
  exact mul_le_mul_of_nonneg_left (dominates w δ q) (rate_nonneg hi w)

theorem visible_control [Nonempty X] (hi : Interior J K) (hb : 0 ≤ β) (hs : Simple E)
    (δ : ℝ) :
    Summable (visibleTerm E J K β δ) ∧
    0 ≤ chance E J K β δ ∧ chance E J K β δ ≤ 1 ∧
    (∀ q, order (q+1) → occupation E J K β (q+1) ≤
      δ^q + (1-δ^q)*chance E J K β δ) := by
  have h0 := (term_series hs J K β (q:=0) (Or.inl rfl)).summable
  have h1 (i) := visible_range hi hb E δ i
  have h2 := Summable.of_nonneg_of_le (fun i => (h1 i).1) (fun i => (h1 i).2) h0
  have hz : 0 < ∑' i, term E J K β 0 i := by rw [terms_zero hs]; exact partition_pos ..
  unfold chance
  refine ⟨h2,div_nonneg (tsum_nonneg fun i => (h1 i).1) hz.le,
    (div_le_one hz).mpr (h2.tsum_le_tsum (fun i => (h1 i).2) h0),?_⟩
  intro q hq
  have hh := (term_series hs J K β hq).summable.tsum_le_tsum
    (visible_dom hi hb E δ q) ((h0.mul_left _).add (h2.mul_left _))
  rw [Summable.tsum_add (h0.mul_left _) (h2.mul_left _),
    tsum_mul_left,tsum_mul_left] at hh
  rw [occupation,← mul_div_assoc,div_le_iff₀ hz,add_mul,div_mul_cancel₀ _ hz.ne']
  exact hh

end Loops
end Nematic
