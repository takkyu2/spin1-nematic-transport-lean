module

public import Nematic.OrderMean

/-!
# Joint local and translation-invariant order moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.OrderMean

variable {U : Ultrafilter ℕ} {M N : Joint Cell} {ω : State}

def base (M : Joint Cell) : State := fun w => M w []

theorem base_joint (U : Ultrafilter ℕ) (ω : State) : base (joint U ω) = ω := by
  funext w
  rw [base,joint]

def Coherent (U : Ultrafilter ℕ) (M : Joint Cell) :=
  ∀ w i l, HasAvg U (fun x => M (w ++ [(x,i)]) l) (M w (i::l))

theorem joint_bound (h : Local ω) (U : Ultrafilter ℕ) (w : Word Cell) (l : List Ind) :
    ‖joint U ω w l‖ ≤ 1 := by
  induction l generalizing w with
  | nil => rw [joint]; exact h.bound _
  | cons i l ih =>
    rw [joint]
    exact (avg_spec U (f:=fun x => joint U ω (w ++ [(x,i)]) l) (fun _ => ih _)).2

theorem coherent (h : Local ω) (U : Ultrafilter ℕ) : Coherent U (joint U ω) := by
  intro w i l
  rw [joint]
  exact (avg_spec U (f:=fun x => joint U ω (w ++ [(x,i)]) l) (fun _ => joint_bound h U _ _)).1

theorem Coherent.ext (h : Coherent U M) (k : Coherent U N) (he : base M = base N) : M = N := by
  funext w l
  induction l generalizing w with
  | nil => exact congrFun he w
  | cons i l ih => exact (h w i l).unique (by simp_rw [ih]; exact k w i l)

theorem Coherent.add (h : Coherent U M) (k : Coherent U N) : Coherent U (M+N) :=
  fun w i l => (h w i l).add (k w i l)

theorem Coherent.scale (h : Coherent U M) (c : ℝ) : Coherent U (c • M) :=
  fun w i l => (h w i l).scale c

theorem Coherent.push (h : Coherent U M) (A : Mat) : Coherent U (Nematic.push A M) := by
  intro w i l
  simp only [push_apply,List.cons_append]
  exact sum fun j => (h w i (l ++ [j])).mul (A j.1 j.2)

theorem Coherent.move (h : Coherent U M) (A : Mat) (w : Word Cell) :
    HasAvg U (fun x => tailAt (base M) x A w) (base (Nematic.push A M) w) := by
  simp only [base,tailAt,push_apply,List.nil_append]
  exact sum fun i => (h w i []).mul (A i.1 i.2)

theorem joint_shift (h : TI ω) (hu : Expands U) (z : Cell) (w : Word Cell) (l : List Ind) :
    joint U ω (relabel (z+·) w) l = joint U ω w l := by
  induction l generalizing w with
  | nil => simp only [joint,h.2]
  | cons i l ih =>
    have hl := coherent h.1 U
    apply ((hl _ i l).shift hu (fun _ => joint_bound h.1 U _ _) z).unique
    have he (x : Cell) : joint U ω (relabel (z+·) w ++ [(x+z,i)]) l =
        joint U ω (w ++ [(x,i)]) l := by
      rw [add_comm x z]
      simpa only [relabel_append,relabel_cons,relabel_nil] using ih (w ++ [(x,i)])
    simp_rw [he]
    exact hl w i l

theorem joint_point (h : TI ω) (hu : Expands U) (i : Ind) (l : List Ind) :
    joint U ω [] (i::l) = joint U ω [(0,i)] l := by
  refine (coherent h.1 U [] i l).unique ?_
  have he (x : Cell) : joint U ω [(x,i)] l = joint U ω [(0,i)] l := by
    simpa using joint_shift h hu x [(0,i)] l
  simp only [List.nil_append,he]
  exact const _ _

theorem projected (h : TI ω) (hu : Expands U) {A : Mat} (ha : Mirror A) :
    Valid (base (push (effect A) (joint U ω))) := by
  intro X _ p
  let s : Finset Cell := Finset.univ.map p
  let F := fun x => if x ∈ s then (0 : Table X) else
    (fun w => tailAt ω x (effect A) (relabel p w))
  have hp (x) : Rep (F x) := by
    dsimp only [F]
    split
    · simpa only [zero_smul] using (rep_pure (0 : Wave X)).scale (le_refl (0:ℝ))
    · rename_i hx
      exact tailAt_pos (effect_proj ha) h.1.valid p (by simpa [s] using hx)
  refine Rep.closed_limit (f:=fun L => sample L F) (l:=(U:Filter ℕ)) ?_ ?_
  · apply tendsto_pi_nhds.mpr
    intro w
    have ht := (coherent h.1 U).move (effect A) (relabel p w)
    rw [base_joint] at ht
    have hc := ht.congr (g:=fun x => F x w) hu s (fun x hx => by simp [F,hx])
    simpa only [HasAvg,sample,block,Finset.sum_apply,Pi.smul_apply] using hc
  · exact Eventually.of_forall fun L =>
      Rep.sum fun i => Rep.scale (Rep.sum fun j =>
        (hp (liftSite L j - liftSite L i)).scale (inv_nonneg.mpr (volume_pos L).le))
        (inv_nonneg.mpr (volume_pos L).le)

theorem effect_eq (h : Local ω) (U : Ultrafilter ℕ) (A : Mat) :
    base (push (effect A) (joint U ω)) = (1/2:ℝ) • (ω + base (push A (joint U ω))) := by
  funext w
  have hr := (coherent h U).move (effect A) w
  have ht := ((const U (ω w)).add ((coherent h U).move A w)).scale (1/2 : ℝ)
  rw [base_joint] at hr ht
  apply hr.unique
  have he (x : Cell) : tailAt ω x (effect A) w = (1/2:ℝ) • (ω w + tailAt ω x A w) := by
    have hm : ∑ i : Ind, (1 : Mat) i.1 i.2 * ω (w ++ [(x,i)]) = ω w := by
      simp [Matrix.one_apply,Fintype.sum_prod_type,ite_mul,h.trace]
    simp only [tailAt,effect,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,mul_assoc,
      add_mul,← Finset.mul_sum,Finset.sum_add_distrib,hm,Complex.real_smul,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat]
  simp_rw [he]
  exact ht

theorem projected_split (U : Ultrafilter ℕ) (h : TI ω) (A : Mat) :
    base (push (effect A) (joint U ω)) + base (push (effect (-A)) (joint U ω)) = ω := by
  have hn : push (-A) (joint U ω) = -push A (joint U ω) := by ext : 2; simp [push_apply]
  rw [effect_eq h.1,effect_eq h.1,hn,show ∀ M, base (-M) = -base M from fun _ => rfl]
  module

end Nematic.OrderMean
