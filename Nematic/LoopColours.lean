module

public import Nematic.LoopGeometry

/-!
# Independent three-colour sums on each connected component
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix

def colour (c : C) : ℝ := (if c = 0 then 1 else 0) - 1/3
def oneWeight (q : ℕ) := (∑ c, colour c ^ q) / 3

theorem weight_one : oneWeight 1 = 0 := by norm_num [oneWeight,colour,C,Fin.sum_univ_three]
theorem weight_two : oneWeight 2 = 2/9 := by norm_num [oneWeight,colour,C,Fin.sum_univ_three]
theorem weight_three : oneWeight 3 = 2/27 := by norm_num [oneWeight,colour,C,Fin.sum_univ_three]

variable {I : Type}

def dye (i : I) (r : C) := Equiv.addRight (fun j : I => if j=i then r else 0)

theorem dye_self (i : I) (r : C) (s : I → C) : dye i r s i = s i + r := by
  simp [dye]

theorem dye_other {i j : I} (h : j ≠ i) (r : C) (s : I → C) : dye i r s j = s j := by
  simp [dye,h]

variable [Fintype I]

theorem colour_moment (i : I) (q : ℕ) (f : (I → C) → ℝ)
    (hf : ∀ r s, f (dye i r s) = f s) :
    ∑ s, colour (s i) ^ q * f s = oneWeight q * ∑ s, f s := by
  let g := fun s : I → C => colour (s i)^q * f s
  have h1 (s : I → C) : (∑ r, g (dye i r s)) = (3*oneWeight q) * f s := by
    simp only [g,dye_self,hf,← Finset.sum_mul]
    have h : ∑ r : C, colour (s i+r) ^ q = ∑ r, colour r ^ q :=
      Equiv.sum_comp (Equiv.addLeft (s i)) (fun r => colour r^q)
    rw [h,oneWeight]; ring
  have h2 (r : C) : (∑ s, g (dye i r s)) = ∑ s, g s := Equiv.sum_comp _ _
  have h3 : (∑ r, ∑ s, g (dye i r s)) = (3:ℝ) * ∑ s, g s := by
    simp only [h2,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,C]
    norm_num
  rw [Finset.sum_comm] at h3
  simp only [h1,← Finset.mul_sum] at h3
  change ∑ s, g s = _
  linarith

theorem single_power (i : I) (q : ℕ) :
    ∑ s : I → C, colour (s i)^q = oneWeight q * (3:ℝ)^(Fintype.card I) := by
  simpa [Fintype.card_fun,C] using colour_moment i q (fun _ => 1) (fun _ _ => rfl)

theorem colours_two (i j : I) :
    ∑ s : I → C, colour (s i) * colour (s j) =
      if i=j then (2/9 : ℝ)*3^(Fintype.card I) else 0 := by
  by_cases h : i = j
  · subst j
    simp only [ite_true,← sq,single_power,weight_two]
  rw [ite_eq_right h]
  simpa only [pow_one,weight_one,zero_mul] using colour_moment i 1 (fun s => colour (s j))
    (fun r s => by rw [dye_other (Ne.symm h)])

theorem single_cancel {i j k : I} (h : j ≠ i) (g : k ≠ i) :
    ∑ s : I → C, colour (s i) * (colour (s j) * colour (s k)) = 0 := by
  simpa only [pow_one,weight_one,zero_mul] using colour_moment i 1
    (fun s => colour (s j)*colour (s k)) (fun r s => by rw [dye_other h,dye_other g])

theorem colours_three (i j k : I) :
    ∑ s : I → C, colour (s i) * (colour (s j) * colour (s k)) =
      if i=j ∧ i=k then (2/27 : ℝ)*3^(Fintype.card I) else 0 := by
  by_cases h : i = j
  · subst j
    by_cases g : i = k
    · subst k
      simp [show ∀ a : ℝ, a*(a*a) = a^3 from fun _ => by ring,single_power,weight_three]
    rw [ite_eq_right (fun hh => g hh.2),← single_cancel g g]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [ite_eq_right (fun hh => h hh.1)]
  by_cases g : i = k
  · subst k
    rw [← single_cancel h h]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact single_cancel (Ne.symm h) (Ne.symm g)

end Nematic.Loops
