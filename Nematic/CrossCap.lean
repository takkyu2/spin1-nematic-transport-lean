module

public import Nematic.FiniteSeries

/-!
# A two-field infrared estimate for a signed cross correlation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Spectral

open Finset

/-- Only tests with identical spatial profile are needed. The source and the
second trial field have one common lattice derivative. -/
def Paired (a w b : Cov) : Prop :=
  ∀ (F : Finset Cell) (f : Cell → ℝ) (t : ℝ),
  0 ≤ kernelForm F (drift a) f f * (t*t) +
    (-2 * kernelForm F (drift w) f f) * t + kernelForm F b f f

variable {a b w : Cov} {A B : Symbol} {S : Functional}

theorem Paired.fejer (h : Paired a w b) (L : ℕ) (k : Zone) (t : ℝ) :
    0 ≤ Spectral.fejer L (drift a) k * (t*t) +
      (-2 * Spectral.fejer L (drift w) k) * t + Spectral.fejer L b k := by
  let F := square L
  have hv := volume_pos L
  have hs := add_nonneg (h F (fun x => cs x k) t) (h F (fun x => sn x k) t)
  simp only [Spectral.fejer,ContinuousMap.smul_apply,smul_eq_mul,poly_eval]
  exact (mul_nonneg (inv_nonneg.mpr hv.le) hs).trans_eq (by unfold F; ring)

theorem Paired.cap (h : Paired a w b) (L : ℕ) (k : Zone) :
    Spectral.fejer L (drift w) k ≤
      squareRoot (Spectral.fejer L (drift a) * Spectral.fejer L b) k := by
  have hd := discrim_le_zero (h.fejer L k)
  unfold discrim at hd
  change _ ≤ Real.sqrt (Spectral.fejer L (drift a) k * Spectral.fejer L b k)
  exact Real.le_sqrt_of_sq_le (by linarith only [hd])

theorem Paired.right (h : Paired a w b) (hb : Series b B) (k : Zone) : 0 ≤ B k := by
  apply ge_of_tendsto' (((continuous_eval_const k).tendsto _).comp hb.limit)
  intro n
  simpa using h.fejer n k 0

theorem Paired.left (h : Paired a w b) (ha : Series a A)
    (hz : 0 ≤ A 1) (k : Zone) : 0 ≤ A k := by
  by_cases he : k = 1
  · simpa only [he] using hz
  have hp : 0 < edgeWeight k := by
    have := smooth_strict k he
    change (1/2:ℝ)*(1+gamma k) < 1 at this
    change 0 < 1-gamma k
    linarith
  apply nonneg_of_mul_nonneg_right _ hp
  change 0 ≤ (edgeWeight*A) k
  apply ge_of_tendsto' (((continuous_eval_const k).tendsto _).comp ha.drift.limit)
  intro n
  let x := Spectral.fejer n (drift a) k
  let y := Spectral.fejer n (drift w) k
  let z := Spectral.fejer n b k
  have hh (t : ℝ) : 0 ≤ x * (t*t) + (-2*y) * t + z := h.fejer n k t
  change 0 ≤ x
  by_contra! hx
  let q := z / (-x) + 1
  have hz' : 0 ≤ z := by simpa using hh 0
  have hq : 1 ≤ q := le_add_of_nonneg_left (div_nonneg hz' (by linarith))
  have hq' : x * q = -z+x := by
    have hx0 := hx.ne
    unfold q
    field_simp
  have hl : x * (q*q) ≤ x * q := mul_le_mul_of_nonpos_left (le_mul_of_one_le_left
    (zero_le_one.trans hq) hq) hx.le
  linarith only [hx,hq',hl,hh q,hh (-q)]

theorem Paired.weigh (h : Paired a w b) (ha : Series a A) (hb : Series b B)
    (hw : Models w S) {P : Symbol} (ht : Trig P) (hp : ∀ k, 0 ≤ P k) :
    S (edgeWeight*P) ≤ uniform (squareRoot (edgeWeight*A*B) * P) := by
  have h₁ := hw.drift.trig ht
  have h₂ := (squareRoot_continuous.tendsto _).comp (ha.drift.limit.mul hb.limit)
  have h₃ := (uniform_inc.continuous.tendsto _).comp
    (h₂.mul (tendsto_const_nhds (x:=P)))
  apply le_of_tendsto_of_tendsto' h₁ h₃
  intro n
  exact uniform_inc _ _ (fun k => mul_le_mul_of_nonneg_right (h.cap n k) (hp k))

open Real

theorem pass_cost {x y d h r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 ≤ d) (hh : 0 ≤ h) (hr : 4*h*√d ≤ r) :
    8 * (√(d*x*y)*h) ≤ r * (x+y) := by
  rw [mul_assoc, sqrt_mul hd]
  have hi : 2*√(x*y) ≤ x+y := by
    have ht := sq_sqrt (mul_nonneg hx hy)
    nlinarith only [ht,sq_nonneg (x-y),hx,hy,sqrt_nonneg (x*y)]
  calc
    _ = 4*h*√d*(2*√(x*y)) := by ring
    _ ≤ _ := mul_le_mul hr hi (by positivity) ((by positivity : 0 ≤ 4*h*√d).trans hr)

theorem Paired.discount (h : Paired a w b) (ha : Series a A) (hb : Series b B)
    (hz : 0 ≤ A 1) (hw : Models w S) {P : Symbol}
    (ht : Trig P) (hp : ∀ k, P k ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    2 * S ((1 - smooth^n)*P) ≤ green (A+B) := by
  have hi := h.weigh ha hb hw ((highPass_trig n).mul ht)
    (fun k => mul_nonneg (highPass_nn n k) (hp k).1)
  have he : S ((1-smooth^n)*P) = 4 * S (edgeWeight * (highPass n * P)) := by
    rw [← highPass_identity,smul_mul_assoc,map_smul,smul_eq_mul,mul_assoc,edgeWeight]
  rw [he,← mul_assoc,show (2:ℝ)*4=8 by norm_num]
  apply le_trans (mul_le_mul_of_nonneg_left hi (by norm_num))
  apply ge_of_tendsto (green_odd (A+B))
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← smul_eq_mul,← map_smul]
  apply uniform_inc
  intro k
  change 8 * (√(edgeWeight k * A k * B k) * (highPass n k * P k)) ≤
    binPoly (2*m+1) k * (A k + B k)
  apply le_trans _ (pass_cost (h.left ha hz k) (h.right hb k) (edge_nn k)
      (highPass_nn n k) (binPoly_bound (by omega) k))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (highPass_nn n k) (hp k).2) (sqrt_nonneg _)) (by norm_num)

end Nematic.Spectral
