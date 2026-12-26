module

public import Nematic.Probes

/-!
# A local polynomial calculus for lattice currents
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open Patch

def token (w : Word Cell) : Fields := fun D y => lab D (relabel (y+·) w)
def Known (V : Fields) : Prop := ∃ (I : Type) (_ : Fintype I) (c : I → ℂ) (w : I → Word Cell),
  ∀ y, ∀ᶠ D in (atTop : Filter Domain), V D y = ∑ i, c i • token (w i) D y

variable {V W : Fields}

theorem token_known (w : Word Cell) : Known (token w) :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => w,fun _ => Eventually.of_forall fun _ => by simp⟩

theorem Known.congr (h : Known V)
    (he : ∀ x, ∀ᶠ D in (atTop : Filter Domain), V D x = W D x) : Known W := by
  obtain ⟨I,fi,c,w,h⟩ := h
  exact ⟨I,fi,c,w,fun y => (he y).mp ((h y).mono fun _ h1 h2 => h2.symm.trans h1)⟩

theorem Known.scale (h : Known V) (z : ℂ) : Known (fun D x => z • V D x) := by
  obtain ⟨I,fi,c,w,h⟩ := h
  refine ⟨I,fi,fun i => z*c i,w,fun y => ?_⟩
  filter_upwards [h y] with D he
  simp only [he,Finset.smul_sum,smul_smul]

theorem Known.sum {ι : Type} [Fintype ι] (F : ι → Fields) (h : ∀ i, Known (F i)) :
    Known (fun D x => ∑ i, F i D x) := by
  choose I f c w h using h
  let _ := f
  refine ⟨(i : ι) × I i,inferInstance,fun t => c t.1 t.2,fun t => w t.1 t.2,fun y => ?_⟩
  filter_upwards [eventually_all.mpr fun i => h i y] with D he
  rw [Fintype.sum_sigma]
  simp only [he]

theorem Known.mul (h : Known V) (g : Known W) : Known (fun D x => V D x * W D x) := by
  obtain ⟨I,fi,c,w,h⟩ := h
  obtain ⟨L,fl,d,u,g⟩ := g
  refine ⟨I × L,inferInstance,fun t => c t.1*d t.2,fun t => w t.1 ++ u t.2,fun y => ?_⟩
  filter_upwards [h y,g y] with D hh hg
  rw [hh,hg,Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,token,relabel_append,lab_append,mul_comm (d _)]

theorem Known.sub (h : Known V) (g : Known W) : Known (fun D x => V D x - W D x) := by
  let f : Bool → Fields := fun b => if b then V else fun D x => (-1:ℂ) • W D x
  have h1 : ∀ b, Known (f b) := by intro b; cases b; exact g.scale _; exact h
  apply (Known.sum f h1).congr
  exact fun _ => Eventually.of_forall fun _ => by simp [f,sub_eq_add_neg]

theorem Known.core (h : Known V) : EventuallyCore V := by
  obtain ⟨I,fi,c,w,h⟩ := h
  intro x
  filter_upwards [h x,eventually_all.mpr fun i => eventually_ge_atTop (sites (relabel (x+·) (w i)))]
    with D hd hh
  rw [hd]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (lab_mem (hh i))

theorem place_known (A : Mat) : Known (place A) :=
  ⟨Ind,inferInstance,fun i => A i.1 i.2,fun i => [(0,i)],fun _ =>
    Eventually.of_forall fun _ => by simp only [token,relabel_cons,relabel_nil,add_zero,one_lab]; rfl⟩

theorem token_delta (J : ℝ) (w : Word Cell) :
    Known (fun D x => delta (energy D J) (token w D x)) := by
  refine ⟨Child w,inferInstance,fun t => signCost J t.2.1 t.2.2,
    fun t => extendWord w t.1.val t.2.1 t.2.2,fun y => ?_⟩
  filter_upwards [lab_step J y w] with D hd
  rw [token,hd,← Finset.sum_attach (links (sites w)) (fun e => ∑ j : Channel, ∑ b : Bool,
    signCost J j b • lab D (relabel (y+·) (extendWord w e j b)))]
  simp only [Fintype.sum_prod_type,token]
  rfl

theorem Known.delta (h : Known V) (J : ℝ) :
    Known (fun D x => Response.delta (energy D J) (V D x)) := by
  obtain ⟨I,fi,c,w,h⟩ := h
  apply (Known.sum (fun i => fun D x => c i • Response.delta (energy D J) (token (w i) D x))
    (fun i => (token_delta J _).scale _)).congr
  intro x
  filter_upwards [h x] with D he
  rw [he,map_sum]
  simp only [map_smul]

theorem Known.evolve (h : Known V) (J : ℝ) (k : ℕ) : Known (evolved J k V) := by
  induction k with
  | zero => exact h.congr fun _ => Eventually.of_forall fun _ => by simp [evolved]
  | succ k ih =>
    apply (ih.delta J).congr
    intro x
    exact Eventually.of_forall fun _ => by rw [evolved,evolved,pow_succ']; rfl

theorem Known.shift (h : Known V) (z : Cell) : Known (fun D x => V D (x+z)) := by
  obtain ⟨I,fi,c,w,h⟩ := h
  refine ⟨I,fi,c,fun i => relabel (z+·) (w i),fun y => ?_⟩
  filter_upwards [h (y+z)] with D hh
  simp only [hh,token,relabel_comp,Function.comp_def,add_assoc]

end Nematic.Response
