module

public import Nematic.SpinDecay

/-!
# Two arbitrary spin directions and single-axis packets
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix

open RP Packet

variable {ω : State} {z : Cell}

theorem dir_swap (h : TI ω) (hz : z ≠ 0) (a b : C → ℝ) :
    dir ω a b z = dir ω b a (-z) ∧ ‖dir ω a b z‖ = |(dir ω a b z).re| := by
  let F : Domain := {0,z}
  let i : F := ⟨0,by simp [F]⟩
  let j : F := ⟨z,by simp [F]⟩
  have he : i ≠ j := fun e => hz (congrArg Subtype.val e.symm)
  let m := pull (inPatch F) ω
  have hr : Rep m := h.1.rep _
  let A := put i (generator a)
  let B := put j (generator b)
  have hc : A*B = B*A := (put_comm he _ _).eq
  have hf : dir ω a b z = moment m (A*B) := (put_pair m hr i j _ _).symm
  rw [hf]
  constructor
  · have ht (p q : Ind) : ω [(0,p),(-z,q)] = ω [(z,p),(0,q)] := by
      simpa using (h.2 z [(0,p),(-z,q)]).symm
    rw [hc,put_pair m hr j i]
    simp only [dir,two,ht]
    rfl
  have ha : Aᴴ=A := by simp [A,put_adj,generator_adj]
  have hb : Bᴴ=B := by simp [B,put_adj,generator_adj]
  have hg := hr.adj (A*B)
  rw [conjTranspose_mul,ha,hb,← hc] at hg
  have eq : ((moment m (A*B)).re:ℂ) = moment m (A*B) := by
    apply Complex.ext
    · rfl
    have hi := congrArg Complex.im hg
    rw [Complex.conj_im] at hi
    rw [Complex.ofReal_im]
    linarith
  rw [← Real.norm_eq_abs,← Complex.norm_real,eq]

def coord (ω : State) (z : Cell) (i j : C) := -(two ω 0 z (spin i) (spin j)).re

theorem dir_sum (h : Local ω) (a b : C → ℝ) (z : Cell) :
    -(dir ω a b z).re = ∑ i, ∑ j, a i * b j * coord ω z i j := by
  let F : Domain := {0,z}
  let v : F := ⟨0,by simp [F]⟩
  let w : F := ⟨z,by simp [F]⟩
  let m := pull (inPatch F) ω
  have hr : Rep m := h.rep _
  have hf : dir ω a b z = moment m (put v (generator a) * put w (generator b)) :=
    (put_pair m hr v w _ _).symm
  rw [hf,put_gen,put_gen]
  simp only [Matrix.sum_mul]
  simp only [Matrix.mul_sum]
  simp only [smul_mul_assoc,mul_smul_comm,moment_sum,moment_smul,
    put_pair m hr,Complex.re_sum,← Finset.sum_neg_distrib,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change -(b j*(a i*(two ω 0 z (spin i) (spin j)).re)) = _
  unfold coord
  ring

theorem coord_trace (h : Local ω) (hz : z ≠ 0) : ∑ i, coord ω z i i = RP.D ω z := by
  have hh := congrArg Complex.re (spin_equals h hz).1
  rw [spinCorr,Complex.re_sum,Complex.ofReal_re] at hh
  simp only [coord,Finset.sum_neg_distrib,hh,neg_neg]

theorem spin_pair (h : TI ω) (x y : Cell) (hx : 0 ≤ x.1) (hy : 0 ≤ y.1)
    (i j : C) (s t : ℝ) :
    pairing ω (anti x hx (i+2,i+1) s) (anti y hy (j+2,j+1) t) =
      s*t*coord ω (RP.reflect y-x) i j := by
  have he (p q : Ind) : ω [(0,p),(RP.reflect y-x,q)] = ω [(x,p),(RP.reflect y,q)] := by
    simpa using (h.2 x [(0,p),(RP.reflect y-x,q)]).symm
  simp [pairing,anti,coord,two,spin,Fintype.sum_prod_type,single_apply,ite_and,sub_mul,
    mul_sub,ite_mul,mul_ite,Finset.sum_sub_distrib,Complex.I_mul_I,he]
  ring

end Nematic.Velocity
