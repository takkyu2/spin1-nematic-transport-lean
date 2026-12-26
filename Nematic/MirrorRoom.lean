module

public import Nematic.MirrorCapacity

/-!
# An exhaustion symmetric about the bond plane between columns minus one and zero
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Mirror

def region (n : ℕ) : Finset Cell :=
  Finset.Icc (0,-(R n:ℤ)) ((R n:ℤ),(R n:ℤ))

abbrev Half (n : ℕ) := ↥(region n)
abbrev Room (n : ℕ) := Half n ⊕ Half n

variable {n : ℕ} {x : Cell}

theorem in_region : x ∈ region n ↔ 0 ≤ x.1 ∧ radius x ≤ R n := by
  rw [region,Finset.mem_Icc]
  change ((0 ≤ x.1 ∧ -(R n:ℤ) ≤ x.2) ∧ (x.1 ≤ R n ∧ x.2 ≤ R n)) ↔ _
  unfold radius
  omega

theorem in_region_eventually (hx : 0 ≤ x.1) : ∀ᶠ n in atTop, x ∈ region n :=
  (eventually_ge_atTop (radius x)).mono fun n hn => in_region.mpr ⟨hx,
    Nat.le_trans (by omega : radius x ≤ n+1) (scale_ge _ _)⟩

def cut (n : ℕ) : Cut (Room n) (Half n) where
  l := ⟨Sum.inl,fun _ _ e => Sum.inl.inj e⟩
  r := ⟨Sum.inr,fun _ _ e => Sum.inr.inj e⟩
  dis := by simp
  all := by rintro (i|i); exact ⟨i,Or.inl rfl⟩; exact ⟨i,Or.inr rfl⟩

theorem half_side (i : Half n) : 0 ≤ i.val.1 := (in_region.mp i.property).1

theorem opp_side (i : Half n) : (reflect i.val).1 < 0 := by
  have := half_side i
  simp [reflect]
  omega

def place (n : ℕ) : Room n ↪ Cell where
  toFun := Sum.elim (fun i => i.val) (fun i => reflect i.val)
  inj' := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change i.val = reflect j.val at h
      exact False.elim ((opp_side j).not_ge (h ▸ half_side i))
    · change reflect i.val = j.val at h
      exact False.elim ((opp_side i).not_ge (h.symm ▸ half_side j))
    · exact congrArg Sum.inr (Subtype.ext ((show Function.Involutive reflect from
        reflect_sq).injective h))

theorem in_room (h : radius x ≤ R n) : ∃ i, place n i = x := by
  by_cases hx : 0 ≤ x.1
  · exact ⟨Sum.inl ⟨x,in_region.mpr ⟨hx,h⟩⟩,rfl⟩
  have hr : 0 ≤ (reflect x).1 := by simp [reflect]; omega
  exact ⟨Sum.inr ⟨reflect x,in_region.mpr ⟨hr,by rwa [reflect_rad]⟩⟩,reflect_sq x⟩

def siteWeight (n : ℕ) (i : Room n) := bump n (place n i)

theorem shift_sum (n : ℕ) (b : Bool) :
    (∑ i : Room n, bump n (place n i + step b)^2) = ∑ i, siteWeight n i ^ 2 := by
  let S (x y : Room n) :=
    if place n y = place n x + step b then siteWeight n y ^ 2 else 0
  trans ∑ i, ∑ j, S i j
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : radius (place n i + step b) ≤ R n
    · obtain ⟨j,hj⟩ := in_room h
      simp [S,← hj,siteWeight,(place n).injective.eq_iff]
    rw [bump_zero (le_of_not_ge h)]
    have he (j) : S i j = 0 := by
      unfold S siteWeight
      split
      · rename_i e; rw [e,bump_zero (le_of_not_ge h)]; norm_num
      rfl
    simp [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : R n ≤ radius (place n i)
  · simp [S,siteWeight,bump_zero hi]
  have hr := radius_step (place n i - step b) b
  rw [sub_add_cancel] at hr
  obtain ⟨j,hj⟩ := in_room (show radius (place n i - step b) ≤ R n by omega)
  have he (k) : place n i = place n k + step b ↔ j = k := by
    rw [← (place n).injective.eq_iff,hj,sub_eq_iff_eq_add]
  simp [S,he]

end Nematic.RP
