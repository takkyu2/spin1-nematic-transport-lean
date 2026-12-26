module

public import Nematic.OrderLaw

/-!
# Conditioning an extreme minimum leaves its local state invariant
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.OrderMean


variable {U : Ultrafilter ℕ} {ω η ξ : State} {J K : ℝ} {A : Mat}

theorem face_compact (J K : ℝ) : IsCompact (face J K) := by
  apply (isCompact_univ_pi (fun _ : Word Cell => isCompact_closedBall (0:ℂ) 1)).of_isClosed_subset
    (face_closed J K)
  intro ψ hψ w _
  simpa using (show Minimizes J K ψ from hψ).1.1.bound w

theorem split_point (hw : ω ∈ (face J K).extremePoints ℝ) (hv : Valid η) (hi : Inv η)
    (hx : Valid ξ) (hj : Inv ξ) (he : η+ξ=ω) :
    η = (η []).re • ω := by
  have h : Minimizes J K ω := hw.1
  have hu := congrArg (fun ψ : State => (ψ []).re) he
  simp only [Pi.add_apply,Complex.add_re,h.1.1.unit,Complex.one_re] at hu
  rcases hv.weight.2.eq_or_lt with hz|hp
  · rw [hv.zero hz.symm];simp
  rcases hx.weight.2.eq_or_lt with hz|hq
  · rw [hx.zero hz.symm,add_zero] at he
    rw [he,h.1.1.unit,Complex.one_re,one_smul]
  have ho : (η []).re⁻¹ • η = ω := by
    apply hw.2 (split_min h hv hi hx hj he hp) (split_min h hx hj hv hi
      ((add_comm _ _).trans he) hq)
    exact ⟨_,_,hp,hq,hu,by rw [smul_inv_smul₀ hp.ne',smul_inv_smul₀ hq.ne',he]⟩
  rw [← ho,smul_inv_smul₀ hp.ne']

theorem point_mirror (hu : Expands U) (hw : ω ∈ (face J K).extremePoints ℝ) (ha : Mirror A)
    (w : Word Cell) (l : List Ind) :
    push A (joint U ω) w l = push A (joint U ω) [] [] * joint U ω w l := by
  have h : Minimizes J K ω := hw.1
  let t := (base (push (effect A) (joint U ω)) []).re
  have he : base (push (effect A) (joint U ω)) = t • ω :=
    split_point hw (projected h.1 hu ha) (inv_push h.1 hu _)
      (projected h.1 hu ha.neg) (inv_push h.1 hu _) (projected_split U h.1 A)
  rw [effect_eq h.1.1] at he
  have hm := coherent h.1.1 U
  have hf : push A (joint U ω) = (2*t-1) • joint U ω := by
    apply (hm.push A).ext (hm.scale _)
    change _ = (2*t-1) • base (joint U ω)
    rw [base_joint,sub_smul,one_smul,mul_smul,← he]
    module
  rw [hf]
  simp only [Pi.smul_apply,Complex.real_smul,sector_unit (member U h),mul_one]

theorem point_product (hu : Expands U) (hw : ω ∈ (face J K).extremePoints ℝ) :
    ProductForm (joint U ω) := by
  intro w l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l i ih =>
    have he : factorErr (joint U ω) w l i = 0 := factor_err_zero w l
      (fun _ ha => sub_eq_zero.mpr (point_mirror hu hw ha w l)) i
    rw [show joint U ω w (l ++ [i]) = _ from sub_eq_zero.mp he,ih,List.map_append,List.prod_append]
    simp [mul_comm,mul_left_comm]

theorem point_axis (hj : Interior J K) (hw : ω ∈ (face J K).extremePoints ℝ) :
    ∃ z : Axes, ∀ i, ω [(0,i)] = axis z.val.1 z.val.2 i := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : Expands U := Ultrafilter.of_le _
  have h : Minimizes J K ω := hw.1
  obtain ⟨p,n,hp,hn,he⟩ := (oriented hu hj (member U h) (point_product hu hw)).axis_form
  refine ⟨⟨(p,n),hp,hn⟩,fun i => ?_⟩
  change joint U ω [(0,i)] [] = axis p n i
  rw [← joint_point h.1 hu]
  exact he i

theorem point_pair (hu : Expands U) (hw : ω ∈ (face J K).extremePoints ℝ) (i j : Ind) :
    HasAvg U (fun z => ω [(0,i),(z,j)]) (ω [(0,i)] * ω [(0,j)]) := by
  have h : Minimizes J K ω := hw.1
  have he := coherent h.1.1 U [(0,i)] j []
  rw [point_product hu hw [(0,i)] [j]] at he
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,joint_point h.1 hu] at he
  simpa only [List.cons_append,List.nil_append,joint] using he

end Nematic.OrderMean
