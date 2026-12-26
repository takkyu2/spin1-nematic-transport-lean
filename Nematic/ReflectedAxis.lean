module

public import Nematic.ReflectedSpin

/-!
# Reduction of all displacements to shorter odd axial separations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


variable {ω : State} {u : ℝ}

def oddD (ω : State) (i : ℕ) := D ω ((2*i+1:ℤ),0)

theorem midpoint (ht : 0 ≤ 1-2*u) (hu : 0 ≤ u) (h : Minimizes (-u) 1 ω)
    (i j : ℕ) (z : ℤ) :
    2 * |D ω ((i+j+1:ℤ),z)| ≤ oddD ω i + oddD ω j := by
  have he := dipolar ht hu h ((i:ℤ),z) ((j:ℤ),0) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _)
  rw [show reflect ((j:ℤ),0) - ((i:ℤ),z) = -((i+j+1:ℤ),z) by
        ext <;> simp [reflect]; ring,
      show reflect ((i:ℤ),z) - ((i:ℤ),z) = -((2*i+1:ℤ),0) by
        ext <;> simp [reflect]; ring,
      show reflect ((j:ℤ),0) - ((j:ℤ),0) = -((2*j+1:ℤ),0) by
        ext <;> simp [reflect]; ring,D_neg h.1,D_neg h.1,D_neg h.1] at he
  exact he

theorem decreasing {f : ℕ → ℝ} (h : ∀ i, 2*f (i+1) ≤ f i + f (i+2))
    {B : ℝ} (hb : ∀ i, f i ≤ B) : Antitone f := by
  apply antitone_nat_of_succ_le
  intro n
  by_contra! hn
  let d := f (n+1) - f n
  have hp : 0 < d := sub_pos.mpr hn
  have he (m : ℕ) : f (n+m) + d ≤ f (n+m+1) := by
    induction m with
    | zero => simp [d]
    | succ k ih =>
      change f (n+k+1) + d ≤ f (n+k+2)
      linarith only [h (n+k),ih]
  have hh (m : ℕ) : f n + m*d ≤ f (n+m) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith only [ih,he k]
  obtain ⟨m,hm⟩ := exists_nat_gt ((B-f n)/d)
  linarith only [(div_lt_iff₀ hp).mp hm,hh m,hb (n+m)]

theorem odd_decreasing (ht : 0 ≤ 1-2*u) (hu : 0 ≤ u) (h : Minimizes (-u) 1 ω) :
    Antitone (oddD ω) := by
  refine decreasing (fun i => ?_) (B:=18) fun _ => D_le h.1.1 _
  have he := midpoint ht hu h i (i+2) 0
  rw [show (i:ℤ) + ↑(i+2) + 1 = 2*↑(i+1)+1 by omega] at he
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans he

theorem shorter (ht : 0 ≤ 1-2*u) (hu : 0 ≤ u) (h : Minimizes (-u) 1 ω)
    {r d : ℕ} (z : ℤ) (hd : Odd d) (hr : d ≤ r) :
    |D ω ((r:ℤ),z)| ≤ D ω ((d:ℤ),0) := by
  obtain ⟨k,rfl⟩ := hd
  have he := midpoint ht hu h k (r-k-1) z
  rw [show (k:ℤ)+↑(r-k-1)+1 = (r:ℤ) by omega] at he
  rw [show ((↑(2*k+1:ℕ)):ℤ) = 2*k+1 by omega]
  change _ ≤ oddD ω k
  linarith only [he,odd_decreasing ht hu h (show k ≤ r-k-1 by omega)]

end Nematic.RP
