module

public import Nematic.BondExpansion

/-!
# Factorial bounds and exact stabilisation of Heisenberg iterates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open Patch
def scale (A : Mat) := ∑ i : Ind, ‖A i.1 i.2‖

theorem scale_nonneg (A : Mat) : 0 ≤ scale A := Finset.sum_nonneg fun _ _ => norm_nonneg _

def iter (D : Domain) (J : ℝ) (y : Cell) (A : Mat) (k : ℕ) :=
  (delta (energy D J) ^ k) (localOp D y A)

theorem iter_succ (D : Domain) (J : ℝ) (y : Cell) (A : Mat) (k : ℕ) :
    iter D J y A (k+1) = delta (energy D J) (iter D J y A k) := by
  rw [iter,pow_succ']; rfl

def Valid (k : ℕ) (w : Word Cell) :=
  (sites w).card ≤ k+1 ∧ sites w ⊆ cube k

theorem valid_extend {k : ℕ} {w : Word Cell} (h : Valid k w)
    {e : Link} (he : e ∈ links (sites w)) (j : Channel) (b : Bool) :
    Valid (k+1) (extendWord w e j b) := by
  have ht := grow_cube he h.2
  have hh : sites (extendWord w e j b) = sites w ∪ {e.1,tip e} := by
    have he' : sites (ends e j) = {e.1,tip e} := by ext; simp [sites,ends]
    cases b <;> ext x <;> simp [extendWord,he',or_comm,or_left_comm]
  rw [Valid,hh]
  refine ⟨(grow_card he).trans (Nat.add_le_add_right h.1 1), Finset.union_subset
    (h.2.trans (cube_mono (Nat.le_succ _))) ?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with hh|hh
  · exact hh.symm ▸ ht.1
  exact (Finset.mem_singleton.mp hh).symm ▸ ht.2

def rate (A : Mat) (k : ℕ) := scale A * 144^k * (k.factorial : ℝ)
theorem rate_nonneg (A : Mat) (k : ℕ) : 0 ≤ rate A k := by
  have := scale_nonneg A
  unfold rate; positivity

structure Expansion (J : ℝ) (A : Mat) (k : ℕ) where
  I : Type
  fin : Fintype I
  c : I → ℂ
  w : I → Word Cell
  bound : ∑ i, ‖c i‖ ≤ rate A k
  valid : ∀ i, Valid k (w i)
  eval : ∀ y, ∀ᶠ D in (atTop : Filter Domain),
    iter D J y A k = ∑ i, c i • lab D (relabel (y+·) (w i))

attribute [instance] Expansion.fin
variable {J : ℝ} {A : Mat} {k : ℕ}

def seed (J : ℝ) (A : Mat) : Expansion J A 0 where
  I := Ind
  fin := inferInstance
  c i := A i.1 i.2
  w i := [(0,i)]
  bound := by simp [rate,scale]
  valid i := by
    have h : sites ([(0,i)] : Word Cell) = {0} := by ext; simp [sites]
    rw [Valid,h]
    simp [in_cube]
  eval y := Eventually.of_forall fun D => by
    simp only [iter,pow_zero,one_apply_eq_self,localOp,relabel_cons,relabel_nil,
      add_zero,one_lab]

theorem cost_le (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (j : Channel) (b : Bool) :
    ‖signCost J j b‖ ≤ 1 := by
  have h : ‖(J:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_le]; constructor <;> linarith
  have g : ‖1+(J:ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  unfold signCost coupling
  split_ifs <;> simp_all only [norm_neg]

abbrev Child (w : Word Cell) := ↥(links (sites w)) × Channel × Bool

theorem child_count {w : Word Cell} (h : Valid k w) :
    Fintype.card (Child w) ≤ 144 * (k+1) := by
  have hh := (links_card _).trans (Nat.mul_le_mul_left 4 h.1)
  simp only [Child,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,
    Channel,Ind,C,Fintype.card_fin]
  omega

def advance (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (v : Expansion J A k) : Expansion J A (k+1) where
  I := (i : v.I) × Child (v.w i)
  fin := inferInstance
  c t := v.c t.1 * signCost J t.2.2.1 t.2.2.2
  w t := extendWord (v.w t.1) t.2.1.val t.2.2.1 t.2.2.2
  valid t := valid_extend (v.valid _) t.2.1.property _ _
  bound := by
    rw [Fintype.sum_sigma]
    refine le_trans (b := ∑ i, ‖v.c i‖ * (144 * ((k:ℝ)+1))) (Finset.sum_le_sum ?_) ?_
    · intro i _
      have h : (Fintype.card (Child (v.w i)) : ℝ) ≤ 144 * ((k:ℝ)+1) := by
        exact_mod_cast child_count (v.valid i)
      refine le_trans (b := ∑ _ : Child (v.w i), ‖v.c i‖) (Finset.sum_le_sum ?_) ?_
      · intro t _
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (cost_le ht hu _ _)
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [mul_comm]; gcongr
    rw [← Finset.sum_mul]
    apply le_trans (mul_le_mul_of_nonneg_right v.bound (by positivity))
    rw [rate,rate,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)
  eval y := by
    have hg : ∀ᶠ D in (atTop : Filter Domain), ∀ i : v.I,
        delta (energy D J) (lab D (relabel (y+·) (v.w i))) =
          ∑ e ∈ links (sites (v.w i)), ∑ j : Channel, ∑ b : Bool, signCost J j b •
            lab D (relabel (y+·) (extendWord (v.w i) e j b)) :=
      eventually_all.mpr fun i => lab_step J y _
    filter_upwards [v.eval y,hg] with D hd he
    rw [iter_succ,hd,map_sum,Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,he]
    rw [← Finset.sum_attach (links (sites (v.w i))) (fun e => ∑ j : Channel, ∑ b : Bool,
      signCost J j b • lab D (relabel (y+·) (extendWord (v.w i) e j b)))]
    simp only [Fintype.sum_prod_type,Finset.smul_sum,smul_smul]
    rfl

def expand (A : Mat) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) : (k : ℕ) → Expansion J A k
  | 0 => seed J A
  | k+1 => advance ht hu (expand A ht hu k)


theorem iter_mem (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (A : Mat) (y : Cell) (k : ℕ) :
    ∀ᶠ D in (atTop : Filter Domain), iter D J y A k ∈ interior (core D) := by
  let v := expand A ht hu k
  have hg : ∀ᶠ D in (atTop : Filter Domain), ∀ i : v.I, sites (relabel (y+·) (v.w i)) ⊆ D :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  filter_upwards [v.eval y,hg] with D hd he
  rw [hd]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (lab_mem (he i))

theorem iter_comm (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (A : Mat) (y : Cell) (k : ℕ) :
    ∀ᶠ D in (atTop : Filter Domain), ∀ x : Cell, x-y ∉ cube k →
      ∀ B : Mat, Commute (localOp D x B) (iter D J y A k) := by
  let v := expand A ht hu k
  filter_upwards [v.eval y] with D hd x hx B
  rw [hd]
  apply Commute.sum_left
  intro i _
  apply Commute.smul_left
  apply Commute.sum_right
  intro j _
  apply Commute.smul_right
  apply lab_comm
  rw [sites_relabel]
  simp only [Finset.mem_image]
  rintro ⟨z,hz,rfl⟩
  exact hx (by simpa using (v.valid j).2 hz)

end Nematic.Response
