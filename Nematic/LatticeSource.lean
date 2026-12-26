module

public import Nematic.Probes
public import Nematic.Plane

/-!
# Discrete integration by parts without boundary assumptions on the state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace


open Patch
def diff (V : Fields) : Fields := fun D x =>
  ∑ a, ((V D x - V D (x+step a)) - (V D (x-step a) - V D x))

def mask (F : Domain) (f : Cell → ℝ) (D : Domain) : Space D → ℝ :=
  fun x => Spectral.cut F f x.val

theorem starts {M : Type} [AddCommMonoid M]
    (D : Domain) (g : Link → M) (hg : ∀ e, e.1 ∉ D → g e = 0) :
    (∑ e ∈ links D, g e) = ∑ x ∈ D, ∑ a, g (x,a) := by
  have he (e : Link) (_h : e ∈ links D) (he : e ∉ out D) : g e = 0 :=
    hg _ (by simpa [out] using he)
  rw [← Finset.sum_subset (show out D ⊆ links D from Finset.subset_union_left) he,
    out,Finset.sum_product]

theorem stops {M : Type} [AddCommMonoid M]
    (D : Domain) (g : Link → M) (hg : ∀ e, tip e ∉ D → g e = 0) :
    (∑ e ∈ links D, g e) = ∑ x ∈ D, ∑ a, g (x-step a,a) := by
  have he (e : Link) (_h : e ∈ links D) (he : e ∉ (out D).image back) : g e = 0 :=
    hg _ (fun ht => he (Finset.mem_image.mpr ⟨(tip e,e.2),by simp [out,ht],by simp [back,tip]⟩))
  rw [← Finset.sum_subset (show (out D).image back ⊆ links D from Finset.subset_union_right) he,
    Finset.sum_image back_inj.injOn,out,Finset.sum_product]
  rfl

theorem mask_zero {F D : Domain} (h : F ⊆ D) (f : Cell → ℝ) (x : Space D) (hx : ¬core D x) :
    mask F f D x = 0 := ite_eq_right fun hh => hx (h hh)

theorem discrete_source {D F : Domain} (h : F ⊆ D) (A : Mat) (f : Cell → ℝ) :
    source (bonds D) A (mask F f D) = probe F f (diff (place A)) D := by
  let v := Spectral.cut F f
  let V := place A
  have hv (x) (hx : x ∉ D) : v x = 0 := ite_eq_right fun hz => hx (h hz)
  have hs (e : links D) : put (edge e).1 A = V D e.val.1 := (localOp_eq (edge e).1 A).symm
  have ht (e : links D) : put (edge e).2 A = V D (tip e.val) := (localOp_eq (edge e).2 A).symm
  let g := fun e : Link => V D e.1 - V D (tip e)
  have he : source (bonds D) A (mask F f D) =
      ∑ e ∈ links D, ((v e.1 - v (tip e) : ℝ):ℂ) • g e := by
    rw [source,bonds,Finset.sum_image edge_inj.injOn,
      ← Finset.sum_attach (links D) (fun e => ((v e.1 - v (tip e) : ℝ):ℂ) • g e)]
    simp only [hs,ht,g]; rfl
  rw [he]
  simp only [Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib]
  rw [starts _ _ (fun e hh => by simp [hv _ hh]),
    stops _ _ (fun e hh => by simp [hv _ hh]),← Finset.sum_sub_distrib]
  trans ∑ x ∈ D, (v x : ℂ) • diff V D x
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [diff,g,tip,sub_add_cancel,Finset.smul_sum,smul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_subset h (fun x _ hx => by simp [v,Spectral.cut,hx])]
  exact Finset.sum_congr rfl fun x hx => by simp [v,Spectral.cut,hx,V]

def point (z : Cell) := if z = 0 then (1:ℝ) else 0

theorem cut_point (F : Domain) (f : Cell → ℝ) (x : Cell) :
    Spectral.cut F f x = ∑ y ∈ F, f y * point (x-y) := by
  simp [point,sub_eq_zero,mul_ite,Finset.sum_ite_eq,Spectral.cut]

theorem discrete_cost {D F : Domain} (h : F ⊆ D) (f : Cell → ℝ) :
    dirichlet (bonds D) (mask F f D) = kernelForm F (lap point) f f := by
  let v := Spectral.cut F f
  have hv (x) (hx : x ∉ D) : v x = 0 := ite_eq_right fun hz => hx (h hz)
  have he : dirichlet (bonds D) (mask F f D) = ∑ x ∈ D, v x * lap v x := by
    exact (edge_sum D (fun x y => (v x-v y)^2)).trans (by simpa only [sq] using parts hv v)
  rw [he,← Finset.sum_subset h (fun x _ hx => by simp [v,Spectral.cut,hx])]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [show v x = f x from ite_eq_left hx]
  simp only [lap,v,cut_point,Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
  rw [show x+step a-y = x-y+step a by abel,show x-step a-y = x-y-step a by abel]
  ring

end Nematic.Response
