module

public import Nematic.LocalSpectral
public import Nematic.Envelope

/-!
# Finite sections and the exact range of individual commutators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open Patch

theorem energy_adj (D : Domain) (J : ℝ) : (energy D J)ᴴ = energy D J :=
  hamiltonian_hermitian J 1 (neighborhood D).simple

theorem site_eq {D : Domain} (x : Space D) (i : Ind) : site D x.val i = unitOp x i :=
  dite_eq_left x.property

theorem localOp_eq {D : Domain} (x : Space D) (A : Mat) : localOp D x.val A = put x A := by
  simp only [localOp,site_eq,put]

theorem lab_append (D : Domain) (w v : Word Cell) :
    lab D (w ++ v) = lab D w * lab D v := by
  simp [lab]

theorem one_lab (D : Domain) (x : Cell) (i : Ind) : lab D [(x,i)] = site D x i :=
  mul_one _

theorem lab_embedded {D : Domain} (w : Word (Space D)) :
    lab D (relabel (inPatch (region D)) w) = wordOp w := by
  simp [lab,wordOp,relabel,Function.comp_def,inPatch,site_eq]

theorem lab_moment {D : Domain} {ω : State} (h : Local ω) {w : Word Cell}
    (hw : sites w ⊆ region D) : moment (rho D ω) (lab D w) = ω w := by
  obtain ⟨v,rfl⟩ := local_word hw
  rw [lab_embedded]
  exact (h.rep (inPatch (region D))).word v

theorem lab_ti {ω : State} (h : TI ω) (y : Cell) (w : Word Cell) :
    ∀ᶠ D in (atTop : Filter Domain),
      moment (rho D ω) (lab D (relabel (y+·) w)) = ω w := by
  filter_upwards [eventually_ge_atTop (sites (relabel (y+·) w))] with D hd
  rw [lab_moment h.1 (Finset.Subset.trans hd (sub D)), h.2]

theorem lab_comm {x : Cell} {w : Word Cell} (hx : x ∉ sites w) (D : Domain) (i : Ind) :
    Commute (site D x i) (lab D w) := by
  induction w with
  | nil => exact Commute.one_right _
  | cons a w ih =>
    obtain ⟨y,j⟩ := a
    simp [sites] at hx
    refine Commute.mul_right (b := site D y j) ?_ (ih (by simpa [sites] using hx.2))
    unfold site
    split_ifs with h k
    · exact unitOp_commute (fun he => hx.1 (congrArg Subtype.val he)) i j
    · exact Commute.zero_right _
    · exact Commute.zero_left _
    · exact Commute.zero_left _

theorem lab_mem {D : Domain} {w : Word Cell} (hw : sites w ⊆ D) :
    lab D w ∈ interior (core D) := by
  intro x hx i
  rw [← site_eq]
  exact (lab_comm (fun he => hx (hw he)) _ _).symm

def cube (k : ℕ) : Domain :=
  Finset.Icc (-(k : ℤ), -(k : ℤ)) ((k : ℤ), (k : ℤ))

theorem in_cube {x : Cell} {k : ℕ} :
    x ∈ cube k ↔ -(k:ℤ) ≤ x.1 ∧ -(k:ℤ) ≤ x.2 ∧ x.1 ≤ (k:ℤ) ∧ x.2 ≤ (k:ℤ) := by
  rw [cube,Finset.mem_Icc]
  exact and_assoc

theorem cube_card (k : ℕ) : (cube k).card = (2*k+1)^2 := by
  rw [cube, Finset.Icc_prod_def, Finset.card_product, Int.card_Icc]
  dsimp only
  rw [
    show ((k:ℤ) + 1 - -k).toNat = 2*k+1 by omega, sq]

theorem cube_mono {k l : ℕ} (h : k ≤ l) : cube k ⊆ cube l := by
  intro x hx
  rw [in_cube] at hx ⊢
  omega

theorem touching {e : Link} {F : Domain} :
    e ∈ links F ↔ e.1 ∈ F ∨ tip e ∈ F := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact .inl (Finset.mem_product.mp h).1
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact .inr (by simpa [tip,back] using (Finset.mem_product.mp ha).1)
  · rintro (h|h)
    · exact start_mem h _
    · simpa [tip] using end_mem h e.2

theorem links_card (F : Domain) : (links F).card ≤ 4 * F.card := by
  have h : (out F).card = F.card*2 := by simp [out]
  refine (Finset.card_union_le _ _).trans ?_
  have h' : ((out F).image back).card ≤ (out F).card := Finset.card_image_le
  omega

theorem grow_cube {e : Link} {F : Domain} {k : ℕ} (he : e ∈ links F) (hf : F ⊆ cube k) :
    e.1 ∈ cube (k+1) ∧ tip e ∈ cube (k+1) := by
  have h := (touching.mp he).imp (@hf _) (@hf _)
  simp only [in_cube,tip,Prod.fst_add,Prod.snd_add,step] at h ⊢
  cases ha : e.2 <;> simp [ha] at h ⊢ <;> omega

theorem grow_card {e : Link} {F : Domain} (he : e ∈ links F) :
    (F ∪ {e.1,tip e}).card ≤ F.card+1 := by
  rcases touching.mp he with h|h
  · rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ h),
      Finset.union_singleton]
    exact Finset.card_insert_le _ _
  rw [Finset.union_insert,Finset.union_singleton,Finset.insert_eq_of_mem h]
  exact Finset.card_insert_le _ _

end Nematic.Response
