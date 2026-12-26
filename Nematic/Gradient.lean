module

public import Nematic.LowPass
public import Nematic.MirrorCapacity

/-!
# Dual spectral profiles and their lattice gradients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix


structure Probe (A : Mat) : Prop where
  real : ∀ i j, (A i j).im = 0
  adj : Aᴴ = A
  size : rSize A = 2
  limit : scale A ≤ 2
  norm : ∀ D x, ‖localOp D x A‖ ≤ 1

def dot {n : ℕ} (v f : Fin n → ℂ) := ∑ i, (conj (v i) * f i).re
def mass2 {n : ℕ} (v : Fin n → ℂ) := ∑ i, ‖v i‖^2
def power {n : ℕ} (E : Fin n → ℝ) (v : Fin n → ℂ) := ∑ i, E i * ‖v i‖^2

variable {n : ℕ} {D F : Domain} {J : ℝ} {ω : State} {A : Mat}

theorem mass_nn (v : Fin n → ℂ) : 0 ≤ mass2 v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dot_self (v : Fin n → ℂ) : dot v v = mass2 v := by
  simp only [dot,mass2,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

theorem dot_schwarz (v f : Fin n → ℂ) : (dot v f)^2 ≤ mass2 v * mass2 f := by
  rw [← sq_abs]
  have he : |dot v f| ≤ ∑ i, ‖v i‖*‖f i‖ :=
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => by
      simpa only [norm_mul,RCLike.norm_conj] using Complex.abs_re_le_norm (conj (v i)*f i))
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans (Finset.sum_mul_sq_le_sq_mul_sq ..)

def realDot (f : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℝ] ℝ where
  toFun v := dot v f
  map_add' v w := by simp [dot,add_mul,Finset.sum_add_distrib]
  map_smul' c v := by
    simp [dot,Complex.real_smul,mul_assoc,Finset.mul_sum]

def test (b : BasisOn J ω D) (f : Fin b.n → ℂ) : Op (Space D) →ₗ[ℝ] ℝ :=
  (realDot f).comp ((LinearMap.pi (readout b.good)).restrictScalars ℝ)

def profile (b : BasisOn J ω D) (A : Mat) (f : Fin b.n → ℂ) (x : Cell) :=
  dot (channel b A x) f

theorem profile_sq (hl : Local ω) (b : BasisOn J ω D) (ha : Probe A)
    (f : Fin b.n → ℂ) (x : Cell) : profile b A f x ^ 2 ≤ mass2 f := by
  have h := contracted b.good (hl.rep _) (show rho D ω [] = 1 from hl.unit) (localOp D x A)
  have hm : mass2 (channel b A x) ≤ 1 :=
    h.trans (pow_le_one₀ (norm_nonneg _) (ha.norm D x))
  exact (dot_schwarz ..).trans (mul_le_of_le_one_left (mass_nn _) hm)

def payoff (v p : Cell → ℝ) (e : Link) :=
  2 * ((v e.1-v (tip e)) * (p e.1-p (tip e))) - (v e.1-v (tip e))^2

theorem source_test (b : BasisOn J ω D) (A : Mat) (v : Cell → ℝ) (f : Fin b.n → ℂ) :
    let u := fun x : Space D => v x.val
    2 * dot (b.a (source (bonds D) A u)) f - dirichlet (bonds D) u =
    ∑ e ∈ links D, payoff v (profile b A f) e := by
  dsimp only
  change 2 * test b f (source (bonds D) A _) - _ = _
  have he (x : Space D) : test b f (put x A) = profile b A f x.val := by
    rw [profile,channel,localOp_eq]; rfl
  rw [source,dirichlet]
  simp only [map_sum,Complex.coe_smul,map_smul,map_sub,he,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact edge_sum D (fun x y => 2*((v x-v y)*(profile b A f x-profile b A f y)) - (v x-v y)^2)

theorem domination (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (ha : Probe A) (b : BasisOn J ω D) (hf : region F ⊆ D)
    (v : Cell → ℝ) (hv : ∀ x, x ∉ F → v x = 0) (f : Fin b.n → ℂ) :
    (∑ e ∈ links D, payoff v (profile b A f) e) ≤ power b.E f := by
  let u := fun x : Space D => v x.val
  have he : source (bonds D) A u ∈ Response.interior (core D) := by
    apply Submodule.sum_mem
    intro e he
    by_cases hh : e.1.val ∈ D ∧ e.2.val ∈ D
    · apply Submodule.smul_mem
      apply Submodule.sub_mem
      · rw [← localOp_eq]; exact interior_local hh.1 _
      rw [← localOp_eq]; exact interior_local hh.2 _
    have h0 : e.1.val ∉ F ∧ e.2.val ∉ F := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact not_or.mp (fun h => hh
        ⟨hf (both_mem (touching.mpr h)).1,hf (both_mem (touching.mpr h)).2⟩)
    simp [u,hv _ h0.1,hv _ h0.2]
  have h := b.good.susceptibility hm ht hu (neighborhood D) ha.real ha.adj u
    (fun x hx => hv _ (fun h => hx (hf (sub _ h)))) he f
  rw [← source_test]
  rw [ha.size,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact h

end Nematic.Velocity
