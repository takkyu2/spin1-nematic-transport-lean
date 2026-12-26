module

public import Nematic.Remainder

/-!
# A finite positive functional for the inverse square-root lattice kernel
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Spectral

open Finset

theorem summable_evenMass : Summable evenMass := by
  refine summable_of_sum_range_le (fun i => (evenMass_pos i).le) (c := allowance 0) ?_
  intro n
  calc
    _ ≤ ∑ i ∈ range n, (allowance i - allowance (i+1)) :=
      sum_le_sum fun i _ => le_sub_iff_add_le.mpr (evenMass_charge i)
    _ ≤ _ := by
      rw [sum_range_sub']
      have := evenMass_pos n
      unfold allowance
      exact sub_le_self _ (by positivity)

theorem bounded_avg {h : Symbol} (hh : ∀ k, 0 ≤ h k) (f : Symbol) :
    ‖uniform (h*f)‖ ≤ ‖f‖ * uniform h := by
  have t := (uniform_inc.weighted hh).bound f
  simpa [weighted,mul_comm,Real.norm_eq_abs] using t

theorem summable_pairs (f : Symbol) :
    Summable fun n => uniform (binPair n * f) := by
  refine Summable.of_norm_bounded (summable_evenMass.mul_left ‖f‖) fun n => ?_
  rw [← paired_average]
  exact bounded_avg (binPair_nn n) f

/-- Integration against the inverse square-root singularity. Pairing the
even and odd steps gives a nonnegative summand even at negative gamma. -/
def green : Functional where
  toFun f := ∑' n, uniform (binPair n * f)
  map_add' f g := by
    simp only [mul_add,map_add]
    exact (summable_pairs f).tsum_add (summable_pairs g)
  map_smul' a f := by
    simp only [mul_smul_comm,map_smul,smul_eq_mul,RingHom.id_apply,tsum_mul_left]

theorem green_inc : Increasing green := by
  apply mono_of_positive
  intro f hf
  exact tsum_nonneg fun n =>
    uniform_inc.pos fun k => mul_nonneg (binPair_nn n k) (hf k)

theorem pair_sum (n : ℕ) : binPoly (2*n) = ∑ i ∈ range n, binPair i := by
  induction n with
  | zero => simp [binPoly]
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,binPoly_step,binPoly_step,ih,
      sum_range_succ,binPair,add_assoc]

theorem green_even (f : Symbol) :
    Tendsto (fun n => uniform (binPoly (2*n) * f)) atTop (𝓝 (green f)) := by
  simp only [pair_sum,Finset.sum_mul,map_sum]
  exact (summable_pairs f).hasSum.tendsto_sum_nat

theorem green_odd (f : Symbol) :
    Tendsto (fun n => uniform (binPoly (2*n+1) * f)) atTop (𝓝 (green f)) := by
  have he : Tendsto (fun n => uniform ((bin (2*n) • gamma^(2*n)) * f)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun n => ‖f‖ * evenMass n) ?_ ?_
    · intro n
      have h : ∀ x, 0 ≤ (bin (2*n) • gamma^(2*n)) x := fun x =>
        mul_nonneg (bin_pos _).le (Even.pow_nonneg (even_two_mul n) (gamma x))
      simpa only [map_smul,smul_eq_mul,even_integral,evenMass] using bounded_avg h f
    · simpa using summable_evenMass.tendsto_atTop_zero.const_mul ‖f‖
  simpa only [binPoly_step,add_mul,map_add,add_zero] using (green_even f).add he

def weight (m : ℕ) (x : Cell) : ℝ :=
  bin m * ((walks m (x.1+x.2) : ℝ) * (walks m (x.1-x.2) : ℝ) / 4^m)

theorem green_steps (x : Cell) :
    Tendsto (fun n => ∑ i ∈ range n, (weight (2*i) x + weight (2*i+1) x))
      atTop (𝓝 (green (cs x))) := by
  simpa only [pair_sum,Finset.sum_mul,map_sum,binPair,add_mul,smul_mul_assoc,map_add,
    map_smul,smul_eq_mul,walk_integral,weight] using green_even (cs x)

end Nematic.Spectral
