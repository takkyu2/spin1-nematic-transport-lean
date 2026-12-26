module

public import Nematic.CurrentMoment

/-!
# The contact term from the same nearest-neighbour Hamiltonian
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open Patch

theorem flux_remote (J : ℝ) (S : Mat) (D : Domain) (x : Cell) (b : Bool)
    (h0 : x ≠ 0) (hb : x ≠ step b) :
    Commute (place S D x) (flux J S b D 0) := by
  have h1 := (piece_remote D J (0,b) x S h0.symm (by simpa [tip] using hb.symm)).symm
  have h2 := local_pair_comm D x 0 S S h0
  exact (h1.mul_right h2).sub_right (h2.mul_right h1)

theorem flux_pair (J : ℝ) (a : C → ℝ) {D : Domain} (h0 : (0:Cell) ∈ D) (b : Bool) :
    let S := generator a
    Commute (place S D 0 + place S D (step b)) (flux J S b D 0) := by
  let S := generator a
  have h1 : Commute (place S D 0 + place S D (step b)) (hopping J b D 0) := by
    simpa [tip,place,S,hopping] using (piece_rotation (start_mem h0 b) J a).symm
  have h2 := (Commute.refl (place S D 0)).add_left
    (local_pair_comm D (step b) 0 S S (by cases b <;> simp [step]))
  exact (h1.mul_right h2).sub_right (h2.mul_right h1)

variable {ω : State} {J : ℝ}

theorem contact_bond (hw : TI ω) (J : ℝ) (a : C → ℝ) (b : Bool) (f : Cell → ℝ) :
    pairSum ω (place (generator a)) (flux J (generator a) b) f =
      (f 0 - f (step b)) * stiffnessBond J ω (generator a) b := by
  let S := generator a
  let c := corr ω (place S) (flux J S b)
  have hk := (place_known S).kernel (flux_known J S b) hw
  have hsb : step b ≠ (0:Cell) := by cases b <;> simp [step]
  have hm : c (step b) = -c 0 := by
    obtain ⟨D,h,h',hd⟩ := ((hk 0 0).and ((hk (step b) 0).and
      (eventually_ge_atTop ({0} : Domain)))).exists
    rw [sub_zero] at h h'
    have he := number_zero (rho D ω) (flux_pair J a (hd (by simp)) b)
    have hadd {F G P : Op (Space D)} :
        number (rho D ω) (F+G) P = number (rho D ω) F P + number (rho D ω) G P := by
      simp only [number,delta_apply,Matrix.add_mul,Matrix.mul_add,moment_add,moment_sub,
        Complex.add_re,Complex.sub_re]
      ring
    rw [hadd,h,h'] at he
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)
  change (∑ᶠ z, f z * c z) = (f 0 - f (step b)) * c 0
  rw [finsum_eq_sum_of_support_subset _ (s:={step b,0}) ?_,Finset.sum_pair hsb,hm]
  · ring
  intro z hz
  by_contra hn
  simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  obtain ⟨D,he⟩ := (hk z 0).exists
  rw [sub_zero] at he
  exact hz (show f z * c z = 0 by
    rw [show c z = 0 from he.symm.trans (number_zero _ (flux_remote J S D z b hn.2 hn.1)),mul_zero])

theorem pair_div_right {V : Fields} {T : Bool → Fields} (hw : TI ω) (hv : Known V)
    (ht : ∀ b, Known (T b)) (f : Cell → ℝ) :
    pairSum ω V (divergence T) f = ∑ b, pairSum ω V
      (T b) (fun z => f z - f (z - step b)) := by
  have he : blend (fun _ : Unit => 1) (fun _ => V) = V := by funext D x; simp [blend]
  rw [div_blend]
  have hh := pair_blend hw (T:=fun _ : Unit => V) (fun _ => hv) (diff_known ht)
    (fun _ => 1) (fun _ => 1) f
  rw [he] at hh
  simpa only [Fintype.sum_unique,one_mul,pair_diff_right hw hv ht] using hh

theorem optical_contact (hw : TI ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (a : C → ℝ) (e : Spatial) :
    optic J ω a e 0 = diamagnetic J ω (generator a) e := by
  let S := generator a
  have hs := pair_finset (at_kernel ht hu hw S 0) (short_kernel ht hu hw S 0) (curvature e)
  change (∑ z ∈ cube (2*0+1), curvature e z * kernelAt J ω S 0 z) = _
  rw [← hs]
  have hh : pairSum ω (place S) (evolved J (2*0+1) (place S)) (curvature e) =
      pairSum ω (place S) (divergence (flux J S)) (curvature e) := by
    apply pair_congr
    intro z
    filter_upwards [eventually_ge_atTop ({0} : Domain)] with D hd
    simp only [evolved,Nat.mul_zero,zero_add,pow_one,continuity (x:=0) (hd (by simp)) J a,S]
  rw [hh,pair_div_right hw (place_known S) (flux_known J S),diamagnetic]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [contact_bond hw J a]
  simp only [curvature,coord_sub,sub_self,axisWeight,show coord e 0 = 0 by simp [coord]]
  ring

end Nematic.Response
