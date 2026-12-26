module

public import Nematic.RoomGap

/-!
# Selecting near-minimal pure vectors for a fixed local test
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


variable {X : Type} [Fintype X] {m : Table X}

def yieldForm (u : ℝ) (p : X → Cell) (w : X → ℝ) : Table X →ₗ[ℝ] ℝ where
  toFun := yieldBound u p w
  map_add' m k := by
    have he (x y) : yieldAt u (m+k) x y = yieldAt u m x y + yieldAt u k x y := by
      have hh := score_add (-u) 1 {(x,y)} m k
      simp only [score,Finset.sum_singleton] at hh
      simp only [yieldAt,hh,Pi.add_apply,Complex.add_re]
      ring
    simp only [yieldBound,he,mul_add,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by split <;> simp
  map_smul' c m := by
    have he (x y) : yieldAt u (c • m) x y = c * yieldAt u m x y := by
      have hh := score_scale (-u) 1 {(x,y)} c m
      simp only [score,Finset.sum_singleton] at hh
      simp only [yieldAt,hh,Pi.smul_apply,Complex.smul_re,smul_eq_mul,mul_sub]
    simp only [yieldBound,he,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by split <;> ring

theorem pure_test (hm : m ∈ ensembles X) (F : Table X →ₗ[ℝ] ℝ) :
    ∃ ψ : Wave X, mass ψ = 1 ∧ F m ≤ F (pureMoments ψ) := by
  obtain ⟨ψ,rfl⟩ := ensemble_family hm
  choose φ hφ he using fun i => pure_normalize (ψ i)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => F (pureMoments (φ i)))
    Finset.univ_nonempty
  refine ⟨φ i,hφ i,?_⟩
  have hw : ∑ j, mass (ψ j) = 1 := by
    have hh := ensemble_empty hm
    rwa [family_empty,Complex.ofReal_eq_one] at hh
  rw [family,map_sum]
  refine (Finset.sum_le_sum (g:=fun j => mass (ψ j) * F (pureMoments (φ i))) fun j hj => ?_).trans_eq ?_
  · rw [he,map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hi j hj) (mass_nonneg _)
  rw [← Finset.sum_mul,hw,one_mul]

variable {u : ℝ} {ω : State}

theorem select_one {n : ℕ} (m : Table (Room n)) (hm : m ∈ ensembles (Room n))
    (F : Table (Room n) →ₗ[ℝ] ℝ) (s : ℝ) :
    ∃ ψ : Wave (Room n), mass ψ = 1 ∧
      s * F m - gap u n m ≤ s * F (pureMoments ψ) - gap u n (pureMoments ψ) := by
  obtain ⟨ψ,hψ,he⟩ := pure_test hm (s • F + yieldForm u (place n) (siteWeight n))
  refine ⟨ψ,hψ,?_⟩
  change s * F m + yieldBound u (place n) (siteWeight n) m ≤
    s * F (pureMoments ψ) + yieldBound u (place n) (siteWeight n) (pureMoments ψ) at he
  unfold gap
  linarith

theorem select (ht : 0 ≤ 1-2*u) (hu : 0 ≤ u) (h : Minimizes (-u) 1 ω)
    (F : ∀ n, Table (Room n) →ₗ[ℝ] ℝ) {c d : ℝ} (hc : 0 < c)
    (he : ∀ᶠ n in atTop, F n (pull (place n) ω) = c)
    (hb : ∀ n ψ, mass ψ = 1 → F n (pureMoments ψ) ≤ d) :
    ∃ ψ : ∀ n, Wave (Room n), (∀ n, mass (ψ n) = 1) ∧
      Vanishes (fun n => gap u n (pureMoments (ψ n))) ∧
      ∀ᶠ n in atTop, c/2 < F n (pureMoments (ψ n)) := by
  let m := fun n => pull (place n) ω
  let e := fun n => gap u n (m n)
  let s (n : ℕ) := Real.sqrt (|e n|) + 1/(n+1:ℝ)
  have hz : Tendsto e atTop (𝓝 0) := gap_zero h
  have hs : Vanishes s := by
    have hi : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)
    simpa only [abs_zero,Real.sqrt_zero,add_zero,s,Vanishes] using hz.abs.sqrt.add hi
  have hp (n) : 0 < s n := by unfold s; positivity
  choose ψ hm hh using fun n => select_one (u:=u) (m n) (h.1.1 _ _) (F n) (s n)
  refine ⟨ψ,hm,?_,?_⟩
  · apply ((hs.mul (d-c)).add (show Vanishes e from hz)).squeeze (fun n => gap_nonneg ht hu (hm n))
    filter_upwards [he] with n hn
    change F n (m n) = c at hn
    have hf := hh n
    rw [hn] at hf
    change _ ≤ (d-c)*s n + gap u n (m n)
    linarith only [hf,mul_le_mul_of_nonneg_left (hb n _ (hm n)) (hp n).le]
  filter_upwards [he,hs.small (by positivity : 0 < c/2)] with n hn kn
  change F n (m n) = c at hn
  have hf := hh n
  rw [hn] at hf
  have ha : gap u n (m n) ≤ s n ^ 2 := by
    have hr : Real.sqrt |e n| ≤ s n := le_add_of_nonneg_right (by positivity)
    exact (le_abs_self (e n)).trans ((Real.sq_sqrt (abs_nonneg _)).ge.trans
      ((sq_le_sq₀ (by positivity) (hp n).le).mpr hr))
  apply (mul_lt_mul_iff_right₀ (hp n)).mp
  linarith only [hf,ha,mul_lt_mul_of_pos_left kn (hp n),gap_nonneg ht hu (hm n)]

end Nematic.RP
