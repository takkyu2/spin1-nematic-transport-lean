module

public import Nematic.FieldKernel
public import Nematic.CrossWindow
public import Nematic.LatticeSource

/-!
# Static and first-moment forms of arbitrary local polynomials
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open Patch Spectral

theorem lab_adj (D : Domain) (w : Word Cell) : (lab D w)ᴴ = lab D (adjW w) := by
  induction w with
  | nil => simp [lab]
  | cons i w ih =>
    rw [show i::w = [i] ++ w by rfl,lab_append,adjW_append,lab_append,
      conjTranspose_mul,ih]
    congr 1
    change (lab D [(i.1,i.2)])ᴴ = lab D [(i.1,i.2.swap)]
    simp only [one_lab]
    unfold site
    split
    · rw [unitOp_adj]
    simp

variable {J : ℝ} {ω : State} {V W : Fields} {D : Domain} {s : Bool}

theorem Known.adjoint (h : Known V) : Known (fun D x => (V D x)ᴴ) := by
  obtain ⟨I,fi,c,w,h⟩ := h
  refine ⟨I,fi,fun i => conj (c i),fun i => adjW (w i),fun x => ?_⟩
  filter_upwards [h x] with D he
  simp [he,conjTranspose_sum,token,lab_adj,relabel_adjW]

theorem Known.add (h : Known V) (g : Known W) : Known (fun D x => V D x + W D x) := by
  simpa only [neg_one_smul,sub_neg_eq_add] using h.sub (g.scale (-1))

structure Minimum (J : ℝ) (ω : State) : Prop where
  opt : Minimizes J 1 ω
  bars : 0 ≤ 1+2*J
  swaps : 0 ≤ -J

/-- False for an equal-time form, true for one insertion of the Hamiltonian. -/
def action (J : ℝ) (s : Bool) (D : Domain) : Op (Space D) →ₗ[ℂ] Op (Space D) :=
  if s then delta (energy D J) else LinearMap.id

def form (J : ℝ) (ω : State) (s : Bool) {D : Domain} (A B : Op (Space D)) : ℝ :=
  (moment (rho D ω) (Aᴴ * action J s D B)).re

theorem Known.action (h : Known V) (J : ℝ) (s : Bool) :
    Known (fun D x => Response.action J s D (V D x)) := by
  cases s
  · exact h
  exact h.delta J

theorem Minimum.rep (h : Minimum J ω) (D : Domain) : Rep (rho D ω) :=
  h.opt.1.1.rep _

theorem Minimum.still (h : Minimum J ω) (D : Domain) : Steady (rho D ω) (energy D J) (core D) :=
  steady h.opt h.bars h.swaps (neighborhood D)

theorem Minimum.pos (h : Minimum J ω) (s : Bool) {A : Op (Space D)}
    (ha : A ∈ interior (core D)) : 0 ≤ form J ω s A A := by
  cases s
  · exact (h.rep D).square A
  exact positive h.opt h.bars h.swaps (neighborhood D) ha

theorem Minimum.sym (h : Minimum J ω) (s : Bool) {A B : Op (Space D)}
    (ha : A ∈ interior (core D)) (hb : B ∈ interior (core D)) :
    form J ω s A B = form J ω s B A := by
  unfold form
  rw [← Complex.conj_re (moment _ (Bᴴ * _)),← (h.rep D).adj,conjTranspose_mul,
    conjTranspose_conjTranspose]
  cases s
  · rfl
  exact congrArg Complex.re ((h.still D).move (energy_adj D J) ha hb)

def gram (J : ℝ) (ω : State) (s : Bool) (V W : Fields) : Cov :=
  fun z => limUnder (atTop : Filter Domain) fun D => form J ω s (V D z) (W D 0)

theorem Known.view (h : Known V) (g : Known W) (hw : TI ω) (J : ℝ) (s : Bool)
    (x y : Cell) : ∀ᶠ D in (atTop : Filter Domain),
    form J ω s (V D x) (W D y) = gram J ω s V W (x-y) := by
  obtain ⟨b,hb⟩ := ((h.shift (x-y)).adjoint.mul (g.action J s)).mean hw
  have h0 : ∀ᶠ D in (atTop : Filter Domain), form J ω s (V D (x-y)) (W D 0) = b.re := by
    simpa only [form,zero_add] using (hb 0).mono fun _ he => congrArg Complex.re he
  rw [gram,(tendsto_const_nhds.congr' (h0.mono fun _ he => he.symm)).limUnder_eq]
  simpa only [form,add_sub_cancel] using (hb y).mono fun _ he => congrArg Complex.re he

theorem form_sum {ι κ : Type} (J : ℝ) (ω : State) (s : Bool) (I : Finset ι) (L : Finset κ)
    (v : ι → ℝ) (f : κ → ℝ) (F : ι → Op (Space D)) (G : κ → Op (Space D)) :
    form J ω s (∑ i ∈ I, (v i : ℂ) • F i) (∑ j ∈ L, (f j : ℂ) • G j) =
      ∑ i ∈ I, ∑ j ∈ L, v i * f j * form J ω s (F i) (G j) := by
  simp only [form,map_sum,map_smul,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    moment_sum,moment_smul,Complex.re_sum,Complex.re_ofReal_mul,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem Known.form_probe (h : Known V) (g : Known W) (hw : TI ω) (J : ℝ) (s : Bool)
    (F : Domain) (v f : Cell → ℝ) : ∀ᶠ D in (atTop : Filter Domain),
    form J ω s (probe F v V D) (probe F f W D) = kernelForm F (gram J ω s V W) v f := by
  filter_upwards [(eventually_all_finset F).mpr fun x _ =>
    (eventually_all_finset F).mpr fun y _ => h.view g hw J s x y] with D hd
  rw [probe,probe,form_sum,kernelForm]
  exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [hd x hx y hy]

theorem Minimum.diag (h : Minimum J ω) (s : Bool) (g : Known V) :
    PositiveKernel (gram J ω s V V) := by
  intro I _ p v
  obtain ⟨D,hd,he⟩ := ((eventually_all.mpr fun i => eventually_all.mpr fun j =>
    g.view g h.opt.1 J s (p i) (p j)).and (eventually_all.mpr fun i => g.core (p i))).exists
  have hh := h.pos s (A:=∑ i, (v i : ℂ) • V D (p i)) (Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (he i))
  simpa only [form_sum,hd] using hh


theorem gram_swap (h : Minimum J ω) (hv : Known V) (hw : Known W) (s : Bool) (z : Cell) :
    gram J ω s V W (-z) = gram J ω s W V z := by
  obtain ⟨D,h1,h2,h3,h4⟩ := ((hv.view hw h.opt.1 J s 0 z).and ((hw.view hv h.opt.1 J s z 0).and
    ((hv.core 0).and (hw.core z)))).exists
  rw [zero_sub] at h1
  rw [sub_zero] at h2
  rw [← h1,← h2]
  exact h.sym s h3 h4

theorem Minimum.models (h : Minimum J ω) (hv : Known V) (hw : Known W) (s : Bool) :
    ∃ S, Models (gram J ω s V W) S := by
  apply Models.polar (h.diag s (hv.add hw)) (h.diag s (hv.sub hw))
  let U : Fields := fun D x => V D x + W D x
  let R : Fields := fun D x => V D x - W D x
  have he (z : Cell) : gram J ω s U U z - gram J ω s R R z =
      2 * (gram J ω s V W z + gram J ω s W V z) := by
    obtain ⟨D,h1,h2,h3,h4⟩ := (((hv.add hw).view (hv.add hw) h.opt.1 J s z 0).and
      (((hv.sub hw).view (hv.sub hw) h.opt.1 J s z 0).and
      ((hv.view hw h.opt.1 J s z 0).and (hw.view hv h.opt.1 J s z 0)))).exists
    simp only [sub_zero] at h1 h2 h3 h4
    rw [show gram J ω s U U z = _ from h1.symm,show gram J ω s R R z = _ from h2.symm,
      ← h3,← h4]
    simp only [form,conjTranspose_add,conjTranspose_sub,map_add,map_sub,
      Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,moment_add,
      moment_sub,Complex.add_re,Complex.sub_re]
    ring
  intro z
  have hm := he (-z)
  rw [gram_swap h hw hv s] at hm
  have hp := he z
  rw [← gram_swap h hv hw s] at hp
  change gram J ω s U U _ + gram J ω s U U _ -
    (gram J ω s R R _ + gram J ω s R R _) = _
  linarith only [hp,hm]

end Nematic.Response
