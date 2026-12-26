module

public import Nematic.Growth
public import Nematic.Fejer

/-!
# Two real probes and the square-window Fourier limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

theorem coord_sub (e : Spatial) (x y : Cell) : coord e (x-y) = coord e x - coord e y := by
  simp [coord]; ring

theorem wave_sub (e : Spatial) (p : ℝ) (x y : Cell) :
    wave e p (x-y) = wave e p x * wave e p y + sine e p x * sine e p y := by
  rw [wave,coord_sub,mul_sub,Real.cos_sub]; rfl

theorem wave_add (e : Spatial) (p : ℝ) (x y : Cell) :
    wave e p (x+y) = wave e p x * wave e p y - sine e p x * sine e p y := by
  have h : coord e (x+y) = coord e x + coord e y := by simp [coord]; ring
  rw [wave,h,mul_add,Real.cos_add]; rfl

theorem wave_bound (e : Spatial) (p : ℝ) (x : Cell) : |wave e p x| ≤ 1 :=
  Real.abs_cos_le_one _

theorem overlap_bound (L : ℕ) (z : Cell) : |Spectral.overlap L z| ≤ 1 := by
  unfold Spectral.overlap
  have hp := volume_pos L
  rw [abs_div,abs_of_pos hp,div_le_one hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ square L, (1:ℝ) := Finset.sum_le_sum fun _ _ => by split <;> norm_num
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,square_card,volume_eq]; push_cast; ring

def average (L : ℕ) (e : Spatial) (p : ℝ) (c : Cell → ℝ) :=
  (volume L)⁻¹ * (kernelForm (square L) c (wave e p) (wave e p) +
    kernelForm (square L) c (sine e p) (sine e p))

def Short (k : ℕ) (c : Cell → ℝ) := ∀ z, z ∉ cube k → c z = 0

def symbol (k : ℕ) (e : Spatial) (p : ℝ) (c : Cell → ℝ) :=
  ∑ z ∈ cube k, wave e p z * c z

theorem average_eq {k : ℕ} {c : Cell → ℝ} (h : Short k c) (L : ℕ) (e : Spatial) (p : ℝ) :
    average L e p c =
      ∑ z ∈ cube k, (Spectral.overlap L z * wave e p z) * c z := by
  let d (z : Cell) := wave e p z * c z
  have hp := volume_pos L
  have hh (z : Cell) : d z = ∑ t ∈ cube k, if z = t then d z else 0 := by
    rw [Finset.sum_ite_eq]
    by_cases hz : z ∈ cube k
    · simp [hz]
    simp [hz,d,h z hz]
  have ha : average L e p c = (volume L)⁻¹ *
      ∑ x ∈ square L, ∑ y ∈ square L, d (x-y) := by
    simp only [average,kernelForm,← Finset.sum_add_distrib, d,wave_sub,add_mul]
  rw [ha]
  conv_lhs =>
    enter [2,2,x,2,y]
    rw [hh]
  conv_lhs =>
    arg 2
    enter [2,x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [Spectral.shift_sum]; unfold d; field_simp

theorem average_tendsto {k : ℕ} {c : Cell → ℝ} (h : Short k c) (e : Spatial) (p : ℝ) :
    Tendsto (fun L => average L e p c) atTop (𝓝 (symbol k e p c)) := by
  simp_rw [average_eq h]
  apply tendsto_finsetSum
  intro z _
  simpa only [one_mul] using
    ((Spectral.overlap_limit z).mul_const (wave e p z)).mul_const (c z)

theorem short_kernel {J : ℝ} {ω : State} (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (h : TI ω)
    (A : Mat) (j : ℕ) : Short (2*j+1) (kernelAt J ω A j) :=
  fun _ hz => comm_zero ht hu h A A hz

end Nematic.Response
