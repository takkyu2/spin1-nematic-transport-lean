module

public import Nematic.DriftFields

/-!
# Superposition of translated probes in the source and its Dirichlet norm
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open Patch Spectral

open Finset
variable {ι : Type} [Fintype ι]

structure Packet (ι : Type) where
  site : ι → Cell
  coeff : ι → ℝ

namespace Packet
variable (p : Packet ι) (F D : Domain) (f : Cell → ℝ) (t : ℝ)

def apply (V : Fields) : Fields :=
  fun D x => ∑ i, (p.coeff i : ℂ) • V D (x+p.site i)

theorem known {V : Fields} (h : Known V) : Known (p.apply V) :=
  Known.sum (fun i D x => (p.coeff i : ℂ) • V D (x+p.site i))
    fun _ => (h.shift _).scale _

theorem diff_eq (V : Fields) (x : Cell) :
    diff (p.apply V) D x = p.apply (diff V) D x := by
  simp only [diff,Packet.apply,← sum_sub_distrib,Finset.smul_sum,smul_sub]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  rw [show x+step a+p.site i=x+p.site i+step a by abel,
    show x-step a+p.site i=x+p.site i-step a by abel]

def cover : Domain := F.biUnion (fun x => univ.image (fun i => x+p.site i))

theorem contains {x : Cell} (hx : x ∈ F) (i : ι) :
    x + p.site i ∈ p.cover F :=
  mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ (mem_univ i)⟩

def wave (x : Cell) : ℝ :=
  ∑ y ∈ F, ∑ i, if x = y+p.site i then t/4 * f y * p.coeff i else 0

theorem integrate {M : Type} [AddCommMonoid M] [Module ℝ M] (A : Cell → M) :
    (∑ z ∈ p.cover F, p.wave F f t z • A z) =
      ∑ x ∈ F, ∑ i, (t/4 * f x * p.coeff i) • A (x+p.site i) := by
  simp only [wave,sum_smul,ite_smul,zero_smul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [p.contains F hx i]

theorem source_eq (hd : p.cover F ⊆ D) (A : Mat) :
    source (bonds D) A (mask (p.cover F) (p.wave F f t) D) =
      (t:ℂ) • probe F f (quarter (p.apply (place A))) D := by
  rw [discrete_source hd,probe,probe]
  simp only [Complex.coe_smul]
  rw [p.integrate F f t (diff (place A) D)]
  simp only [quarter,p.diff_eq,Packet.apply,Complex.coe_smul,Finset.smul_sum,smul_smul]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by congr 1; ring

def autocorr : Cov :=
  ∑ i, ∑ j, (p.coeff i * p.coeff j) • impulse (p.site j - p.site i)

def intensity : Symbol :=
  ∑ i, ∑ j, (p.coeff i * p.coeff j) • cs (p.site j - p.site i)

theorem polynomial : Series p.autocorr p.intensity :=
  Series.sum _ (fun _ _ => Series.sum _ (fun _ _ => (Series.single _).scale _))

theorem intensity_one : p.intensity 1 = (∑ i, p.coeff i)^2 := by
  simp only [intensity,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    cs_one,mul_one,pow_two,sum_mul_sum]

theorem twist (x y : Cell) :
    lap p.autocorr (x-y) =
      ∑ i, ∑ j, p.coeff i * p.coeff j * lap point (x+p.site i-(y+p.site j)) := by
  simp only [lap,autocorr,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  have he (z : Cell) : impulse (p.site j-p.site i) z = point (z+p.site i-p.site j) := by
    simp [impulse,point,sub_eq_zero,eq_sub_iff_add_eq]
  simp only [he,show x-y+p.site i-p.site j=x+p.site i-(y+p.site j) by abel,
    show x-y+step a+p.site i-p.site j=x+p.site i-(y+p.site j)+step a by abel,
    show x-y-step a+p.site i-p.site j=x+p.site i-(y+p.site j)-step a by abel]
  ring

theorem cost_eq (hd : p.cover F ⊆ D) :
    dirichlet (bonds D) (mask (p.cover F) (p.wave F f t) D) =
    t*t / 4 * kernelForm F (drift p.autocorr) f f := by
  rw [discrete_cost hd]
  let g := p.wave F f t
  have e (k : Cell → ℝ) :
      (∑ z ∈ p.cover F, g z * k z) =
      ∑ x ∈ F, ∑ i, t/4 * f x * p.coeff i * k (x+p.site i) :=
    p.integrate F f t k
  unfold kernelForm
  change (∑ x ∈ p.cover F, ∑ y ∈ p.cover F, g x * g y * lap point (x-y)) = _
  simp_rw [mul_assoc (g _) (g _),← Finset.mul_sum]
  rw [e (fun x => ∑ y ∈ p.cover F, g y * lap point (x-y))]
  simp_rw [fun x => e (fun y => lap point (x-y))]
  simp only [drift,p.twist,Finset.mul_sum,Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Packet
end Nematic.Response
