module

public import Nematic.MomentMatch
public import Nematic.KernelBound

/-!
# Finite test functions and recovery of every fixed moment
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open SpinKubo Patch

def evolved (J : ℝ) (k : ℕ) (V : Fields) : Fields :=
  fun D x => (delta (energy D J)^k) (V D x)

theorem probe_evolved (J : ℝ) (k : ℕ) (F : Domain) (f : Cell → ℝ) (V : Fields) (D : Domain) :
    (delta (energy D J)^k) (probe F f V D) = probe F f (evolved J k V) D := by
  simp only [probe,evolved,map_sum,map_smul]

def EventuallyCore (V : Fields) := ∀ x, ∀ᶠ D in (atTop : Filter Domain),
  V D x ∈ interior (core D)

theorem EventuallyCore.probe_mem {V : Fields} (h : EventuallyCore V) (F : Domain) (f : Cell → ℝ) :
    ∀ᶠ D in (atTop : Filter Domain), probe F f V D ∈ interior (core D) := by
  filter_upwards [(eventually_all_finset F).mpr fun x _ => h x] with D hd
  exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (hd _ hx)

theorem local_adj (D : Domain) (x : Cell) {A : Mat} (ha : Aᴴ = A) :
    (localOp D x A)ᴴ = localOp D x A := by
  by_cases h : x ∈ region D
  · rw [localOp_eq (D := D) ⟨x,h⟩,put_adj,ha]
  simp [localOp,site,h]

theorem probe_adj {A : Mat} (ha : Aᴴ = A) (F : Domain) (f : Cell → ℝ) (D : Domain) :
    (probe F f (place A) D)ᴴ = probe F f (place A) D := by
  simp [probe,place,conjTranspose_sum,local_adj _ _ ha]

def Kernel (ω : State) (V W : Fields) (c : Cell → ℝ) : Prop :=
  ∀ x y, ∀ᶠ D in (atTop : Filter Domain), number (rho D ω) (V D x) (W D y) = c (x-y)

theorem Kernel.sum {V W : Fields} {c : Cell → ℝ} {ω : State}
    (h : Kernel ω V W c) (F : Domain) (v f : Cell → ℝ) :
    ∀ᶠ D in (atTop : Filter Domain),
      number (rho D ω) (probe F v V D) (probe F f W D) = kernelForm F c v f := by
  filter_upwards [(eventually_all_finset F).mpr fun x _ =>
    (eventually_all_finset F).mpr fun y _ => h x y] with D hd
  rw [probe,probe,number_linear,kernelForm]
  exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [hd x hx y hy]

variable {J : ℝ} {ω : State}

theorem sections_exist (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) :
    Nonempty (Sections J ω) := by
  have h (D : Domain) : Nonempty (BasisOn J ω D) := by
    obtain ⟨n,E,a,h⟩ := modes hm ht hu (neighborhood D)
    exact ⟨n,E,a,h⟩
  exact ⟨fun D => Classical.choice (h D)⟩

def kernelAt (J : ℝ) (ω : State) (A : Mat) (j : ℕ) (z : Cell) :=
  comm J A A (2*j+1) z ω

def probeMoment (J : ℝ) (ω : State) (A : Mat) (F : Domain) (f : Cell → ℝ) (j : ℕ) :=
  kernelForm F (kernelAt J ω A j) f f

theorem at_kernel (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (h : TI ω) (A : Mat) (j : ℕ) :
    Kernel ω (place A) (evolved J (2*j+1) (place A)) (kernelAt J ω A j) :=
  fun x y => comm_eventually ht hu h x y A A _

theorem probe_match (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (h : TI ω) (s : Sections J ω)
    {A : Mat} (ha : Aᴴ = A) (F : Domain) (f : Cell → ℝ) (j : ℕ) :
    ∀ᶠ D in (atTop : Filter Domain),
      moments (weight (s D).E ((s D).a (probe F f (place A) D))) (squares (s D).E) j =
        probeMoment J ω A F f j := by
  have hg (k : ℕ) : EventuallyCore (evolved J k (place A)) := fun x => iter_mem ht hu A x _
  filter_upwards [(at_kernel ht hu h A j).sum F f f,
    (eventually_all_finset (Finset.range (2*j+1))).mpr fun k _ => (hg k).probe_mem F f] with D hd he
  rw [(s D).good.oscillator (h.1.rep _) (energy_adj _ _) (probe_adj ha _ _ _) j,
    probe_evolved,hd]
  · rfl
  intro k hk
  rw [probe_evolved]
  exact he k (Finset.mem_range.mpr hk)

end Nematic.Response
