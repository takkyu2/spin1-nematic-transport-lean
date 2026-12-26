module

public import Nematic.LapKernel

/-!
# The exact commutator contact of the quadrupolar source
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace


def turnRate (S A : Mat) : Mat := Complex.I • (S*A-A*S)

def oneSite (ω : State) (B : Mat) := ∑ i : Ind, B i.1 i.2 * ω [(0,i)]
def torque (ω : State) (S A : Mat) := (oneSite ω (turnRate S A)).re

theorem oneSite_eq {ω : State} (h : TI ω) {D : Domain} (x : Space D) (A : Mat) :
    moment (rho D ω) (put x A) = oneSite ω A := by
  rw [put,moment_sum,oneSite]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := (h.1.rep (inPatch (Patch.region D))).word [(x,i)]
  rw [wordOp_cons,wordOp_nil,mul_one] at he
  have hg := h.2 x.val [(0,i)]
  rw [relabel_cons,relabel_nil,add_zero] at hg
  rw [moment_smul]
  exact congrArg _ (he.trans hg)

theorem torque_eq {ω : State} (h : TI ω) {D : Domain} (x : Space D) (S A : Mat) :
    number (rho D ω) (put x A) (put x (-Complex.I • S)) = torque ω S A := by
  rw [torque,← oneSite_eq h x,turnRate,put_smul,put_smul,put_sub,put_mul,put_mul,
    number,delta_apply,Matrix.smul_mul,Matrix.mul_smul,neg_smul,neg_smul]
  rw [← neg_sub',neg_sub,smul_sub]

theorem local_smul (D : Domain) (x : Cell) (z : ℂ) (A : Mat) :
    localOp D x (z • A) = z • localOp D x A := by
  simp only [localOp,Matrix.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

theorem probe_smul (F D : Domain) (f : Cell → ℝ) (z : ℂ) (A : Mat) :
    probe F f (place (z • A)) D = z • probe F f (place A) D := by
  simp only [probe,place,local_smul,Finset.smul_sum,smul_smul,mul_comm z]

theorem torque_kernel {ω : State} (h : TI ω) (S A : Mat) :
    Kernel ω (place A) (place (-Complex.I • S)) (fun z => torque ω S A * point z) := by
  intro x y
  filter_upwards [eventually_ge_atTop ({x,y} : Domain)] with D hd
  have hx : x ∈ Patch.region D := Patch.sub D (hd (by simp))
  have hy : y ∈ Patch.region D := Patch.sub D (hd (by simp))
  rw [place,place,localOp_eq (D:=D) ⟨x,hx⟩,localOp_eq (D:=D) ⟨y,hy⟩,point]
  simp only [sub_eq_zero]
  by_cases hxy : x = y
  · subst y
    rw [ite_eq_left rfl,mul_one,torque_eq h]
  rw [ite_eq_right hxy,mul_zero]
  exact number_zero _ (put_comm (fun he => hxy (congrArg Subtype.val he)) _ _)

theorem lap_scale (c : Cell → ℝ) (t : ℝ) (x : Cell) :
    lap (fun z => t*c z) x = t * lap c x := by
  rw [lap,lap,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem number_im {X : Type} [Fintype X] {m : Table X} (hr : Rep m) {F G : Op X}
    (hf : Fᴴ = F) (hg : Gᴴ = G) :
    number m F (-Complex.I • G) = 2 * (moment m (F*G)).im := by
  have he := hr.adj (F*G)
  rw [conjTranspose_mul,hf,hg] at he
  rw [number,map_smul,moment_smul,delta_apply,moment_sub,he]
  simp [two_mul]

theorem contact {ω : State} (h : TI ω) {S A : Mat} (hs : Sᴴ = S) (ha : Aᴴ = A)
    (F : Domain) (f : Cell → ℝ) :
    ∀ᶠ D in (atTop : Filter Domain),
      2 * (moment (rho D ω) (probe F f (diff (place A)) D * probe F f (place S) D)).im =
        torque ω S A * kernelForm F (lap point) f f := by
  filter_upwards [(torque_kernel h S A).left.sum F f f,eventually_ge_atTop F] with D hd he
  have hb : (probe F f (diff (place A)) D)ᴴ = probe F f (diff (place A)) D := by
    rw [← discrete_source he]
    exact source_herm _ _ ha
  rw [probe_smul,number_im (m:=rho D ω) (h.1.rep _) hb (probe_adj hs _ _ _)] at hd
  rw [hd]
  simp only [kernelForm,lap_scale,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Nematic.Response
