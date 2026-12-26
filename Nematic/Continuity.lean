module

public import Nematic.FieldKernel
public import Nematic.LatticeSource

/-!
# Microscopic continuity equation on every finite section
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open Patch

theorem hopping_known (J : ℝ) (b : Bool) : Known (hopping J b) := by
  refine ⟨Channel,inferInstance,coupling J,ends (0,b),fun x => Eventually.of_forall fun D => ?_⟩
  simp [hopping,piece,token,ends,relabel,tip]

theorem flux_known (J : ℝ) (S : Mat) (b : Bool) : Known (flux J S b) :=
  (hopping_known J b).bracket (place_known S)

theorem axial (D : Domain) (e : links D) : (edge e).1 ≠ (edge e).2 :=
  ((neighborhood D).simple (edge e) (Finset.mem_image_of_mem edge (Finset.mem_attach _ e))).1

theorem piece_adj {D : Domain} {e : Link} (he : e ∈ links D) (J : ℝ) :
    (piece D J e)ᴴ = piece D J e := by
  let t : links D := ⟨e,he⟩
  have h := axial D t
  have hp := pair_adj _ _ h
  have ht := dot_hermitian h
  rw [dot_eq,conjTranspose_sub,hp] at ht
  have hs := sub_left_inj.mp ht
  rw [piece_eq J t,conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,hs,hp]
  simp

theorem local_pair_comm (D : Domain) (x y : Cell) (A B : Mat) (h : x ≠ y) :
    Commute (localOp D x A) (localOp D y B) := by
  apply Commute.sum_left
  intro i _
  apply Commute.smul_left
  apply Commute.sum_right
  intro j _
  apply Commute.smul_right
  rw [← one_lab D y j]
  exact lab_comm (by simp [sites,h]) _ _

theorem piece_remote (D : Domain) (J : ℝ) (e : Link) (x : Cell) (A : Mat)
    (hs : e.1 ≠ x) (ht : tip e ≠ x) :
    Commute (piece D J e) (localOp D x A) := by
  apply Commute.sum_right
  intro i _
  apply Commute.smul_right
  rw [← one_lab]
  exact piece_comm (by simp [touching,sites,hs,ht]) _ _

theorem piece_rotation {D : Domain} {e : Link} (he : e ∈ links D) (J : ℝ) (a : C → ℝ) :
    Commute (piece D J e) (localOp D e.1 (generator a) + localOp D (tip e) (generator a)) := by
  let t : links D := ⟨e,he⟩
  have h := axial D t
  change Commute (piece D J t.val)
    (localOp D (edge t).1.val (generator a) + localOp D (edge t).2.val (generator a))
  rw [piece_eq J t,localOp_eq,localOp_eq,put_gen,put_gen,← Finset.sum_add_distrib]
  apply Commute.sum_right
  intro i _
  rw [← smul_add]
  exact (((spin_swap h i).symm.smul_left _).sub_left
    ((spin_pair h i).symm.smul_left _)).smul_right _

theorem on_edge {D : Domain} {e : Link} (he : e ∈ links D) (J : ℝ) (a : C → ℝ) (x : Cell) :
    delta (piece D J e) (localOp D x (generator a)) =
      (if e.1 = x then flux J (generator a) e.2 D e.1 else 0) -
      (if tip e = x then flux J (generator a) e.2 D e.1 else 0) := by
  have hn : e.1 ≠ tip e := fun h => axial D ⟨e,he⟩ (Subtype.ext h)
  by_cases hs : e.1 = x
  · subst x; rw [ite_eq_left rfl,ite_eq_right hn.symm,sub_zero]; rfl
  rw [ite_eq_right hs,zero_sub]
  by_cases ht : tip e = x
  · subst x
    have hh : delta (piece D J e) (localOp D e.1 (generator a) +
        localOp D (tip e) (generator a)) = 0 := sub_eq_zero.mpr (piece_rotation he J a).eq
    rw [map_add] at hh
    rw [ite_eq_left rfl]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hh)
  rw [ite_eq_right ht,neg_zero]
  exact sub_eq_zero.mpr (piece_remote D J e x _ hs ht).eq

def divergence (F : Bool → Fields) : Fields :=
  fun D x => ∑ b, (F b D x - F b D (x-step b))

theorem continuity {D : Domain} {x : Cell} (hx : x ∈ D) (J : ℝ) (a : C → ℝ) :
    delta (energy D J) (place (generator a) D x) = divergence (flux J (generator a)) D x := by
  rw [place,delta_pieces]
  rw [Finset.sum_congr rfl (fun e he => on_edge he J a x),Finset.sum_sub_distrib]
  rw [starts _ _ (fun e h => ite_eq_right (fun he => h (he.symm ▸ hx))),
    stops _ _ (fun e h => ite_eq_right (fun he => h (he.symm ▸ hx)))]
  simp only [tip,sub_add_cancel,divergence,Finset.sum_sub_distrib]
  rw [Finset.sum_comm,Finset.sum_comm (s:=D)]
  simp [Finset.sum_ite_eq',hx]

end Nematic.Response
