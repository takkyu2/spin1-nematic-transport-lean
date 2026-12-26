module

public import Nematic.OrderLift

/-!
# The minimum-energy face is stable under conditioning on the order
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.OrderMean


variable {U : Ultrafilter ℕ} {M N : Joint Cell} {ω η ξ : State} {J K : ℝ}

theorem energy_linear (J K a b : ℝ) (ω η : State) :
    densityEnergy J K (a • ω + b • η) = a*densityEnergy J K ω + b*densityEnergy J K η := by
  have hg (x y : Cell) : gain J K (a • ω + b • η) x y =
      a*gain J K ω x y + b*gain J K η x y := by
    simp only [gain,Pi.add_apply,Pi.smul_apply,Complex.add_re,Complex.smul_re,smul_eq_mul,
      mul_add,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  simp only [densityEnergy,hg,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

def Inv (ω : State) := ∀ z w, ω (relabel (z+·) w) = ω w

theorem cone_le (h : Minimizes J K ω) (hv : Valid η) (hi : Inv η) :
    (η []).re * densityEnergy J K ω ≤ densityEnergy J K η := by
  rcases hv.weight.2.eq_or_lt with he|hp
  · rw [hv.zero he.symm]
    simp [densityEnergy,gain]
  have ht : TI ((η []).re⁻¹ • η) := ⟨hv.normalize hp,fun z w => by simp only [Pi.smul_apply,hi z]⟩
  have he := energy_linear J K (η []).re⁻¹ 0 η ω
  rw [zero_smul,add_zero,zero_mul,add_zero] at he
  exact (le_inv_mul_iff₀ hp).mp ((h.2 _ ht).trans_eq he)

theorem split_min (h : Minimizes J K ω) (hv : Valid η) (hi : Inv η)
    (hw : Valid ξ) (hj : Inv ξ) (he : η + ξ = ω) (hp : 0 < (η []).re) :
    Minimizes J K ((η []).re⁻¹ • η) := by
  refine ⟨⟨hv.normalize hp,fun z w => by simp only [Pi.smul_apply,hi z]⟩,?_⟩
  intro ν hn
  have ht := energy_linear J K 1 1 η ξ
  rw [one_smul,one_smul,he,one_mul,one_mul] at ht
  have hx := congrArg (fun ρ : State => (ρ []).re) he
  simp only [Pi.add_apply,Complex.add_re,h.1.1.unit,Complex.one_re] at hx
  have hs := energy_linear J K (η []).re⁻¹ 0 η ω
  rw [zero_smul,add_zero,zero_mul,add_zero] at hs
  rw [hs]
  apply le_trans _ (h.2 ν hn)
  rw [inv_mul_le_iff₀ hp]
  linarith only [ht,congrArg (· * densityEnergy J K ω) hx,cone_le h hw hj]

theorem inv_push (h : TI ω) (hu : Expands U) (A : Mat) :
    Inv (base (push A (joint U ω))) := by
  intro z w
  simp only [base,push_apply,joint_shift h hu]

def face (J K : ℝ) := {ω : State | Minimizes J K ω}

theorem isClosed_setOf_forall {ι : Type} {P : State → ι → Prop}
    (h : ∀ i, IsClosed {ω | P ω i}) : IsClosed {ω | ∀ i, P ω i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem face_closed (J K : ℝ) : IsClosed (face J K) := by
  have hti : IsClosed {ω | TI ω} := by
    exact local_closed.inter (isClosed_setOf_forall fun z =>
      isClosed_setOf_forall fun w => isClosed_eq (continuous_apply _) (continuous_apply _))
  have he : IsClosed {ω | ∀ η, TI η → densityEnergy J K ω ≤ densityEnergy J K η} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun η => isClosed_iInter fun _ =>
      isClosed_le (continuous_densityEnergy J K) continuous_const
  exact hti.inter he

theorem face_convex (J K : ℝ) : Convex ℝ (face J K) := by
  intro ω h η k a b ha hb hab
  change Minimizes J K ω at h
  change Minimizes J K η at k
  refine ⟨⟨local_convex (x:=ω) (y:=η) h.1.1 k.1.1 ha hb hab,fun z w => ?_⟩,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,h.1.2,k.1.2]
  intro ν hn
  rw [energy_linear]
  linarith only [mul_le_mul_of_nonneg_left (h.2 ν hn) ha,
    mul_le_mul_of_nonneg_left (k.2 ν hn) hb,congrArg (· * densityEnergy J K ν) hab]

def sector (U : Ultrafilter ℕ) (J K : ℝ) := closedConvexHull ℝ (joint U '' face J K)

theorem member (U : Ultrafilter ℕ) (h : Minimizes J K ω) :
    joint U ω ∈ sector U J K :=
  subset_closedConvexHull (s:=joint U '' face J K) ⟨_,h,rfl⟩

theorem lift_closed (h : M ∈ sector U J K) (P : Joint Cell → Prop)
    (hc : IsClosed {x | P x})
    (hadd : ∀ x, P x → ∀ y, P y → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      P (a • x + b • y))
    (hp : ∀ ω, Minimizes J K ω → P (joint U ω)) : P M := by
  refine (closedConvexHull_min (t := {x | P x}) ?_ ?_ hc) h
  · rintro _ ⟨ψ,hψ,rfl⟩
    exact hp _ hψ
  · exact fun _ hx _ hy _ _ ha hb hab => hadd _ hx _ hy _ _ ha hb hab

theorem min_base (h : M ∈ sector U J K) : Minimizes J K (base M) := by
  refine lift_closed h (fun N => base N ∈ face J K)
    ((face_closed J K).preimage (show Continuous base by unfold base; fun_prop)) ?_ ?_
  · intro x hx y hy a b ha hb hab
    exact face_convex J K (x:=base x) (y:=base y) hx hy ha hb hab
  · intro ω hω
    rw [base_joint]
    exact hω

theorem sector_unit (h : M ∈ sector U J K) : M [] [] = 1 := (min_base h).1.1.unit

theorem sector_bound (h : M ∈ sector U J K) (w : Word Cell) (l : List Ind) :
    ‖M w l‖ ≤ 1 := by
  refine lift_closed h (fun N => ‖N w l‖ ≤ 1) (isClosed_le (by fun_prop) continuous_const)
    ?_ (fun η hη => joint_bound hη.1.1 _ _ _)
  intro x hx y hy a b ha hb hab
  change ‖a • x w l + b • y w l‖ ≤ 1
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  nlinarith

theorem sector_compact (U : Ultrafilter ℕ) (J K : ℝ) : IsCompact (sector U J K) := by
  apply (isCompact_univ_pi (fun _ : Word Cell => isCompact_univ_pi
    (fun _ : List Ind => isCompact_closedBall (0 : ℂ) 1))).of_isClosed_subset
      isClosed_closedConvexHull
  intro M h w _ l _
  simpa using sector_bound h w l

theorem sector_point (hu : Expands U) (h : M ∈ sector U J K) (i : Ind) (l : List Ind) :
    M [] (i::l) = M [(0,i)] l := by
  refine lift_closed h (fun N => N [] (i::l) = N [(0,i)] l)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ (fun _ hm => joint_point hm.1 hu i l)
  intro x hx y hy a b _ _ _
  simp only [Pi.add_apply,Pi.smul_apply,hx,hy]

theorem sector_plus (hu : Expands U) {A : Mat} (ha : Mirror A) (h : M ∈ sector U J K) :
    M + push A M ∈ rays (sector U J K) := by
  have hc := rays_closed (sector_compact U J K) (fun _ => sector_unit)
  refine lift_closed h (fun N => N + push A N ∈ rays (sector U J K))
    (hc.preimage (continuous_id.add (push A).continuous)) ?_ ?_
  · intro x hx y hy a b ha hb _
    rw [map_add,map_smul,map_smul,add_add_add_comm,← smul_add,← smul_add]
    exact rays_add convex_closedConvexHull (rays_smul ha hx) (rays_smul hb hy)
  intro η hη
  let ξ := base (push (effect A) (joint U η))
  have hv : Valid ξ := projected hη.1 hu ha
  obtain ⟨t,ht,ρ,hρ,he⟩ : ∃ t : ℝ, 0 ≤ t ∧ ∃ ρ, Minimizes J K ρ ∧ ξ = t • ρ := by
    rcases hv.weight.2.eq_or_lt with he|hp
    · exact ⟨0,le_rfl,η,hη,by rw [hv.zero he.symm,zero_smul]⟩
    · exact ⟨_,hp.le,_,split_min hη hv (inv_push hη.1 hu _) (projected hη.1 hu ha.neg)
        (inv_push hη.1 hu _) (projected_split U hη.1 A) hp,(smul_inv_smul₀ hp.ne' ξ).symm⟩
  refine ⟨2*t,mul_nonneg (by norm_num) ht,_,member U hρ,?_⟩
  have hco := coherent hη.1.1 U
  apply (hco.add (hco.push A)).ext ((coherent hρ.1.1 U).scale _)
  change base (joint U η) + base (push A (joint U η)) = (2*t) • base (joint U ρ)
  rw [base_joint,base_joint,mul_smul,← he]
  unfold ξ
  rw [effect_eq hη.1.1]
  module

end Nematic.OrderMean
