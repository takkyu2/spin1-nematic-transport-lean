module

public import Nematic.LightCone

/-!
# Matrix-unit expansion on just the bonds touching a word
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open Patch

def shiftLink (y : Cell) (e : Link) : Link := (y+e.1,e.2)
theorem shiftLink_inj (y : Cell) : Function.Injective (shiftLink y) := by
  rintro ⟨x,a⟩ ⟨z,b⟩ h
  simpa [shiftLink] using h
theorem tip_shift (y : Cell) (e : Link) : tip (shiftLink y e) = y+tip e := add_assoc _ _ _

theorem piece_eq {D : Domain} (J : ℝ) (e : links D) :
    piece D J e = (J:ℂ) • swapOp (edge e).1 (edge e).2 -
        (1+J:ℂ) • pairOp (edge e).1 (edge e).2 := by
  have hs (i : Ind) : site D e.val.1 i = unitOp (edge e).1 i := site_eq (edge e).1 _
  have ht (i : Ind) : site D (tip e) i = unitOp (edge e).2 i := site_eq (edge e).2 _
  simp [piece,Fintype.sum_prod_type,coupling,ends,lab,hs,ht,
    swapOp,pairOp,Finset.smul_sum,sub_eq_add_neg]
  simp only [← neg_add_rev,neg_smul,Finset.sum_neg_distrib]

theorem delta_pieces (D : Domain) (J : ℝ) (F : Op (Space D)) :
    delta (energy D J) F = ∑ e ∈ links D, delta (piece D J e) F := by
  have h (e : links D) :
      (J:ℂ) • dotSpin (edge e).1 (edge e).2 - ((1:ℝ):ℂ) • dotSpin (edge e).1 (edge e).2^2 =
        piece D J e - 1 := by
    have hn := (neighborhood D).simple (edge e)
      (Finset.mem_image_of_mem edge (Finset.mem_attach _ e))
    rw [piece_eq,dot_sq hn.1,dot_eq,Complex.ofReal_one,one_smul,smul_sub,add_smul,one_smul]
    abel
  rw [energy,hamiltonian,bonds,Finset.sum_image edge_inj.injOn,
    ← Finset.sum_attach _ (fun e => delta (piece D J e) F)]
  simp only [h,delta_apply,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one]; abel

theorem piece_comm {e : Link} {w : Word Cell} (he : e ∉ links (sites w))
    (D : Domain) (J : ℝ) : Commute (piece D J e) (lab D w) := by
  rw [touching,not_or] at he
  apply Commute.sum_left
  intro j _
  refine Commute.smul_left ?_ _
  simp only [ends,lab,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  exact (lab_comm he.1 D _).mul_left (lab_comm he.2 D _)

theorem shifted_links (y : Cell) (w : Word Cell) :
    (links (sites w)).image (shiftLink y) = links (sites (relabel (y+·) w)) := by
  ext e
  rw [Finset.mem_image,touching,sites_relabel]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨d,hd,rfl⟩
    rw [tip_shift]
    exact (touching.mp hd).imp (fun h => ⟨_,h,rfl⟩) (fun h => ⟨_,h,rfl⟩)
  · intro h
    refine ⟨(e.1-y,e.2),touching.mpr ?_,by simp [shiftLink]⟩
    rcases h with h|h
    · obtain ⟨x,hx,h⟩ := h
      exact .inl (by simp [← h,hx])
    obtain ⟨x,hx,h⟩ := h
    exact .inr (by rw [show tip (e.1-y,e.2) = x from by
                        change y+x = e.1 + step e.2 at h
                        change e.1-y+step e.2 = x
                        rw [show step e.2 = y+x-e.1 by rw [h]; abel]; abel]; exact hx)

theorem active {D : Domain} {w : Word Cell} (hw : sites w ⊆ D) (J : ℝ) :
    delta (energy D J) (lab D w) =
      ∑ e ∈ links (sites w), delta (piece D J e) (lab D w) := by
  rw [delta_pieces]
  symm
  exact Finset.sum_subset (fun e he => touching.mpr ((touching.mp he).imp (@hw _) (@hw _)))
    fun e _ he => sub_eq_zero.mpr (piece_comm he D J).eq

def extendWord (w : Word Cell) (e : Link) (j : Channel) (b : Bool) :=
  if b then ends e j ++ w else w ++ ends e j
def signCost (J : ℝ) (j : Channel) (b : Bool) :=
  if b then coupling J j else -coupling J j

theorem shifted_piece (D : Domain) (J : ℝ) (y : Cell) (w : Word Cell) (e : Link) :
    delta (piece D J (shiftLink y e)) (lab D (relabel (y+·) w)) =
      ∑ j : Channel, ∑ b : Bool, signCost J j b •
        lab D (relabel (y+·) (extendWord w e j b)) := by
  have he (j) : ends (shiftLink y e) j = relabel (y+·) (ends e j) := by
    simp only [ends,tip_shift,relabel_cons,relabel_nil]; rfl
  simp only [piece,delta_apply,he,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    Fintype.sum_bool,signCost,extendWord,Bool.false_eq_true,ite_false,ite_true,
    relabel_append,lab_append,Matrix.smul_mul,Matrix.mul_smul,neg_smul,sub_eq_add_neg]

theorem lab_step (J : ℝ) (y : Cell) (w : Word Cell) :
    ∀ᶠ D in (atTop : Filter Domain),
    delta (energy D J) (lab D (relabel (y+·) w)) =
      ∑ e ∈ links (sites w), ∑ j : Channel, ∑ b : Bool, signCost J j b •
        lab D (relabel (y+·) (extendWord w e j b)) := by
  filter_upwards [eventually_ge_atTop (sites (relabel (y+·) w))] with D hd
  rw [active hd,← shifted_links,Finset.sum_image (shiftLink_inj _).injOn]
  simp only [shifted_piece]

end Nematic.Response
