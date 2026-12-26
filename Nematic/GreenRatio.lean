module

public import Nematic.Green

/-!
# Exact two-step recurrence for arbitrary Green coefficients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Spectral

open Finset

theorem walk_ratio {n : ℕ} {a : ℤ} (h : a.natAbs ≤ n) :
    (((n:ℝ)+2)^2-(a:ℝ)^2) * walks (n+2) a =
      4 * ((n:ℝ)+1) * (n+2) * walks n a := by
  unfold walks
  by_cases he : (a+n)%2=0
  · rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    let k := (a+n).toNat / 2
    have hk : k ≤ n := by unfold k; omega
    have e₀ : (a+↑(n+2)).toNat / 2 = k+1 := by unfold k; omega
    have e₁ : 2 * (k:ℝ) = (a:ℝ)+n := by
      have : 2*(k:ℤ) = a+n := by unfold k; omega
      exact_mod_cast this
    have e₂ := Nat.choose_mul_succ_eq (n+1) (n+1-k)
    rw [Nat.choose_symm (by omega : k ≤ n+1),show n+1+1-(n+1-k) = k+1 by omega,
      show Nat.choose (n+1+1) (n+1-k) = Nat.choose (n+2) (k+1) by
        rw [show n+1-k=n+2-(k+1) by omega,Nat.choose_symm (by omega : k+1 ≤ n+2)]] at e₂
    have e₃ : ((n:ℝ)+2)^2-(a:ℝ)^2 = 4 * (k+1) * ((n+1-k:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      linear_combination (2*k-n+a)*e₁
    rw [e₀,e₃]
    change _ = _ * (n.choose k:ℝ)
    norm_cast
    rw [show 4*(k+1)*(n+1-k)*(n+2).choose (k+1) =
          4 * ((n+2).choose (k+1)*(k+1)) * (n+1-k) by ring,
      ← e₂,show 4 * ((n+1).choose k*(n+1+1)) * (n+1-k) =
          4 * (n+2) * ((n+1).choose k*(n+1-k)) by ring,← Nat.choose_mul_succ_eq]
    ring
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    simp

def numer (m : ℝ) := (2*m+1)*(2*m+3)*(m+1)*(m+2)
def denom (a b m : ℝ) := 4*((m+2)^2-a^2)*((m+2)^2-b^2)

theorem weight_ratio {x : Cell} {m : ℕ} (ha : (x.1+x.2).natAbs ≤ m)
    (hb : (x.1-x.2).natAbs ≤ m) :
    denom (x.1+x.2) (x.1-x.2) m * weight (m+2) x =
    numer m * weight m x := by
  have h0 (n : ℕ) : bin (n+1) = (2*n+1)*bin n/(2*((n:ℝ)+1)) := by
    rw [eq_div_iff (by positivity),mul_comm,bin_step]
  have h1 := walk_ratio ha
  have h2 := walk_ratio hb
  push_cast at h1 h2
  unfold denom numer weight
  rw [pow_add,show m+2=m+1+1 by omega,h0 (m+1),h0 m]
  push_cast
  have h := congrArg₂ (· * ·) h1 h2
  change _ * (_ * (((walks (m+2) _):ℝ) * (walks (m+2) _:ℝ) / _)) = _
  let c := (2*(m:ℝ)+1)*(2*m+3)*bin m / (16*((m:ℝ)+1)*(m+2)*4^m)
  calc
    _ = c * ((((m:ℝ)+2)^2-((x.1:ℝ)+x.2)^2)*walks (m+2) (x.1+x.2) *
        ((((m:ℝ)+2)^2-((x.1:ℝ)-x.2)^2)*walks (m+2) (x.1-x.2))) := by dsimp [c]; field_simp; ring
    _ = _ := by rw [h]; dsimp [c]; field_simp; ring

theorem weight_nn (m : ℕ) (x : Cell) : 0 ≤ weight m x := by
  have := bin_pos m
  unfold weight
  positivity

theorem mass_decr : Antitone evenMass := by
  intro n m h
  unfold evenMass
  exact mul_le_mul (bin_decr (by omega)) (pow_le_pow_left₀ (bin_pos _).le (bin_decr h) _)
    (sq_nonneg _) (bin_pos _).le

theorem mass_tail :
    Tendsto (fun n : ℕ => (n:ℝ) * evenMass (2*n)) atTop (𝓝 0) := by
  let f := fun n => ∑ i ∈ range n, evenMass i
  have h : Tendsto f atTop (𝓝 (∑' i, evenMass i)) :=
    summable_evenMass.hasSum.tendsto_sum_nat
  have hd : Tendsto (fun n => f (2*n) - f n) atTop (𝓝 0) := by
    have hl : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => (show n ≤ 2*n by omega)) tendsto_id
    simpa [Function.comp_def] using (h.comp hl).sub h
  refine squeeze_zero (fun i => mul_nonneg (by positivity) (evenMass_pos _).le) ?_ hd
  intro n
  unfold f
  rw [two_mul n,sum_range_add,add_sub_cancel_left]
  simpa using (sum_le_sum (s:=range n) (f:=fun _ => evenMass (n+n))
    (g:=fun i => evenMass (n+i)) fun i hi =>
    mass_decr (Nat.add_le_add_left (mem_range.mp hi).le _))

theorem walks_even_le (a : ℤ) (n : ℕ) : walks (2*n) a ≤ Nat.centralBinom n := by
  unfold walks
  split
  · exact Nat.choose_le_centralBinom _ _
  · exact Nat.zero_le _

theorem walks_odd_le (a : ℤ) (n : ℕ) : walks (2*n+1) a ≤ 2 * Nat.centralBinom n := by
  rw [walks_step,two_mul (Nat.centralBinom n)]
  exact Nat.add_le_add (walks_even_le ..) (walks_even_le ..)

theorem weight_even_le (x : Cell) (n : ℕ) : weight (2*n) x ≤ evenMass n := by
  rw [weight,evenMass]
  apply mul_le_mul_of_nonneg_left _ (bin_pos _).le
  rw [bin,div_pow,← pow_mul,mul_comm n 2,sq]
  gcongr <;> apply walks_even_le

theorem weight_odd_le (x : Cell) (n : ℕ) : weight (2*n+1) x ≤ evenMass n := by
  rw [weight,evenMass]
  apply mul_le_mul (bin_decr (by omega)) _ (by positivity) (bin_pos _).le
  rw [bin,div_pow,← pow_mul,mul_comm n 2,pow_succ]
  calc
    _ ≤ (((2 * Nat.centralBinom n:ℕ):ℝ) * ((2 * Nat.centralBinom n:ℕ):ℝ)) /
          (4^(2*n)*4:ℝ) := by gcongr <;> apply walks_odd_le
    _ = _ := by push_cast; ring

theorem weight_tail (x : Cell) (δ : ℕ) (hδ : δ ≤ 1) :
    Tendsto (fun n : ℕ => ((4*n+δ:ℕ):ℝ) * weight (4*n+δ) x) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => 4 * (n * evenMass (2*n)) + evenMass (2*n)) atTop (𝓝 0) := by
    have hl : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => (show n ≤ 2*n by omega)) tendsto_id
    simpa [Function.comp_def] using
      (mass_tail.const_mul 4).add (summable_evenMass.tendsto_atTop_zero.comp hl)
  apply squeeze_zero (fun _ => mul_nonneg (by positivity) (weight_nn ..)) _ hs
  intro n
  rw [show 4 * ((n:ℝ) * evenMass (2*n)) + evenMass (2*n) =
    (4*n+1:ℕ) * evenMass (2*n) by push_cast; ring]
  apply mul_le_mul (by exact_mod_cast show 4*n+δ ≤ 4*n+1 by omega) _
    (weight_nn ..) (by positivity)
  interval_cases δ
  · simpa [show 2*(2*n)=4*n by omega] using weight_even_le x (2*n)
  · simpa [show 2*(2*n)=4*n by omega] using weight_odd_le x (2*n)

theorem green_parity (x : Cell) {δ : ℕ} (hδ : δ ≤ 1)
    (hp : (x.1+x.2+δ)%2=0) :
    Tendsto (fun n => ∑ i ∈ range n, weight (2*i+δ) x) atTop (𝓝 (green (cs x))) := by
  convert green_steps x using 2 with n
  exact sum_congr rfl fun i _ => by
    interval_cases δ
    · have h : walks (2*i+1) (x.1+x.2) = 0 := ite_eq_right (by omega)
      simp [weight,h]
    · have h : walks (2*i) (x.1+x.2) = 0 := ite_eq_right (by omega)
      simp [weight,h]

end Nematic.Spectral
