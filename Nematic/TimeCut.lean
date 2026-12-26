module

public import Nematic.LineAverage

/-!
# Finite propagation error at the chosen aspect ratio
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix

variable {D F G : Domain} {J : ℝ} {ω : State} {A : Mat} {n L k r : ℕ} {T : ℝ}

theorem fourth (hL : 128 ≤ L) : 100*(L:ℝ)^4*3^L ≤ 4^L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have h : (128:ℝ) ≤ l := by exact_mod_cast hl
    have hp : ((l:ℝ)+1)^4 ≤ ((129/128)*l)^4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hc : 3*((l:ℝ)+1)^4 ≤ 4*l^4 := by
      rw [mul_pow] at hp
      linarith only [hp,show 0 ≤ (l:ℝ)^4 by positivity]
    rw [Nat.cast_add,Nat.cast_one,pow_succ (3:ℝ),pow_succ (4:ℝ)]
    linarith only [mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ 3^l by positivity),ih]

theorem toll_le (hL : 128 ≤ L) :
    (L:ℝ) * (4*toll (2*L-1) (watch L)*watch L) ≤ 1 := by
  have h : (128:ℝ) ≤ L := by exact_mod_cast hL
  have he : Real.exp (96*watch L) ≤ 3^L := by
    rw [show 96*watch L = (L:ℝ)*(3/4) by unfold watch; ring,Real.exp_nat_mul]
    have hh := Real.exp_le_exp.mpr (show (3:ℝ)/4 ≤ 1 by norm_num)
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
  have hf : (2*((2*L-1:ℕ):ℝ)+3)^2 ≤ (5*(L:ℝ))^2 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : (2:ℝ)^(2*L-1)*2=4^L := by
    rw [← pow_succ,show 2*L-1+1=2*L by omega,pow_mul];norm_num
  unfold toll
  have hg := mul_le_mul hf he (by positivity) (by positivity)
  unfold watch at *
  field_simp
  rw [show (L:ℝ)*96/128 = 96*(L/128) by ring]
  linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg (L:ℝ)),fourth hL,h2,
    show 0 ≤ (L:ℝ)^4 * 3^L by positivity]

end Nematic.Velocity
