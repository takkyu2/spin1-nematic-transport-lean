module

public import Nematic.LatticeSource

/-!
# Moving lattice differences to either argument of the commutator kernel
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace


variable {V W : Fields} {ω : State} {c : Cell → ℝ}

theorem EventuallyCore.diff (h : EventuallyCore V) : EventuallyCore (Response.diff V) := by
  intro x
  filter_upwards [h x,eventually_all.mpr fun a => h (x+step a),
    eventually_all.mpr fun a => h (x-step a)] with D hd hp hm
  exact Submodule.sum_mem _ fun a _ => Submodule.sub_mem _
    (Submodule.sub_mem _ hd (hp a)) (Submodule.sub_mem _ (hm a) hd)

theorem place_core (A : Mat) : EventuallyCore (place A) := by
  intro x
  simpa only [iter,pow_zero,one_apply_eq_self,place] using
    iter_mem (J:=0) (by norm_num) (by norm_num) A x 0

theorem evolved_diff (J : ℝ) (k : ℕ) (V : Fields) :
    evolved J k (diff V) = diff (evolved J k V) := by
  funext D x
  simp only [evolved,diff,map_sum,map_sub]

theorem number_left (D : Domain) (ω : State) (V : Fields) (x : Cell) (F : Op (Space D)) :
    number (rho D ω) (diff V D x) F =
      ∑ a, ((number (rho D ω) (V D x) F - number (rho D ω) (V D (x+step a)) F) -
        (number (rho D ω) (V D (x-step a)) F - number (rho D ω) (V D x) F)) := by
  rw [diff,number_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [number,delta_apply,Matrix.sub_mul,Matrix.mul_sub,moment_sub,Complex.sub_re]
  ring

theorem number_right (D : Domain) (ω : State) (F : Op (Space D)) (V : Fields) (x : Cell) :
    number (rho D ω) F (diff V D x) =
      ∑ a, ((number (rho D ω) F (V D x) - number (rho D ω) F (V D (x+step a))) -
        (number (rho D ω) F (V D (x-step a)) - number (rho D ω) F (V D x))) := by
  simp only [diff,number,map_sum,map_sub,moment_sum,moment_sub,Complex.re_sum,Complex.sub_re]

theorem Kernel.left (h : Kernel ω V W c) : Kernel ω (diff V) W (lap c) := by
  intro x y
  filter_upwards [h x y,eventually_all.mpr fun a => h (x+step a) y,
    eventually_all.mpr fun a => h (x-step a) y] with D hg hp hm
  rw [number_left,lap]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hg,hp,hm,show x+step a-y = x-y+step a by abel,show x-step a-y = x-y-step a by abel]
  ring

theorem Kernel.right (h : Kernel ω V W c) : Kernel ω V (diff W) (lap c) := by
  intro x y
  filter_upwards [h x y,eventually_all.mpr fun a => h x (y+step a),
    eventually_all.mpr fun a => h x (y-step a)] with D hg hp hm
  rw [number_right,lap]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hg,hp,hm,show x-(y+step a) = x-y-step a by abel,show x-(y-step a) = x-y+step a by abel]
  ring

theorem diff_energy {J : ℝ} (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (h : TI ω) (A : Mat)
    (F : Domain) (f : Cell → ℝ) :
    ∀ᶠ D in (atTop : Filter Domain),
      number (rho D ω) (probe F f (diff (place A)) D)
        (delta (energy D J) (probe F f (diff (place A)) D)) =
        kernelForm F (lap (lap (kernelAt J ω A 0))) f f := by
  have hl := (at_kernel ht hu h A 0).left.right.sum F f f
  rw [← evolved_diff] at hl
  filter_upwards [hl] with D hd
  rw [← probe_evolved] at hd
  simpa only [Nat.mul_zero,zero_add,pow_one] using hd

end Nematic.Response
