module

public import Nematic.GramFields

/-!
# Lattice derivatives in static and dynamical cross correlations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open Patch Spectral

def quarter (V : Fields) : Fields := fun D x => ((1/4:ℝ):ℂ) • diff V D x

variable {J : ℝ} {ω : State} {V W : Fields} {D : Domain} {s : Bool}

theorem Known.quarter (g : Known V) : Known (Response.quarter V) := by
  apply Known.scale
  apply Known.sum (fun a D x =>
    ((V D x - V D (x+step a)) - (V D (x-step a) - V D x)))
  intro a
  simp only [sub_eq_add_neg _ (step a)]
  exact (g.sub (g.shift _)).sub ((g.shift _).sub g)

theorem Known.lap_left (g : Known V) (h : Known W) (hw : TI ω) (J : ℝ) (s : Bool) :
    gram J ω s (Response.quarter V) W = drift (gram J ω s V W) := by
  ext z
  obtain ⟨D,hq,hz,hs,ht⟩ := ((g.quarter.view h hw J s z 0).and ((g.view h hw J s z 0).and
    ((eventually_all.mpr fun a => g.view h hw J s (z+step a) 0).and
    (eventually_all.mpr fun a => g.view h hw J s (z-step a) 0)))).exists
  simp only [sub_zero] at hq hz hs ht
  rw [← hq,drift,lap]
  simp only [← hs,← ht,← hz,Response.quarter,diff,form,conjTranspose_add,conjTranspose_sub,
    conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.add_mul,
    Matrix.sub_mul,moment_smul,moment_add,moment_sub,Complex.add_re,
    Complex.sub_re,Complex.re_ofReal_mul,Fintype.sum_bool]
  ring

theorem Known.lap_right (g : Known V) (h : Known W) (hw : Minimum J ω) (s : Bool) :
    gram J ω s V (Response.quarter W) = drift (gram J ω s V W) := by
  ext z
  rw [← neg_neg z,gram_swap hw g h.quarter,h.lap_left g hw.opt.1,neg_neg]
  simp only [drift,lap,show ∀ a : Bool, -z+step a = -(z-step a) from fun _ => by abel,
    show ∀ a : Bool, -z-step a = -(z+step a) from fun _ => by abel,
    gram_swap hw h g s,Fintype.sum_bool]
  ring

theorem form_lin (J : ℝ) (ω : State) (s : Bool) (t : ℝ)
    (A B C : Op (Space D)) :
    form J ω s A (B + (t:ℂ) • C) = form J ω s A B + t * form J ω s A C := by
  simp only [form,map_add,map_smul,Matrix.mul_add,Matrix.mul_smul,moment_smul,moment_add,
    Complex.add_re,Complex.re_ofReal_mul]

theorem form_scale (J : ℝ) (ω : State) (s : Bool) (t : ℝ)
    (A B : Op (Space D)) :
    form J ω s ((t:ℂ) • A) B = t * form J ω s A B := by
  simp only [form,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    moment_smul,Complex.re_ofReal_mul]

theorem Minimum.square (h : Minimum J ω) (s : Bool) (t : ℝ) {A B : Op (Space D)}
    (ha : A ∈ interior (core D)) (hb : B ∈ interior (core D)) :
    form J ω s (A + (t:ℂ) • B) (A + (t:ℂ) • B) =
    form J ω s A A + 2*t*form J ω s B A + t*t*form J ω s B B := by
  let T := A + (t:ℂ) • B
  have ht : T ∈ interior (core D) := Submodule.add_mem _ ha (Submodule.smul_mem _ _ hb)
  rw [form_lin,h.sym s ht ha,h.sym s ht hb,form_lin,form_lin,h.sym s ha hb]
  ring

theorem drift_sub (a b : Cov) : drift (a-b) = drift a - drift b := by
  ext; simp only [drift,lap,Pi.sub_apply,Fintype.sum_bool]; ring

theorem drift_add (a b : Cov) : drift (a+b) = drift a + drift b := by
  ext; simp only [drift,lap,Pi.add_apply,Fintype.sum_bool]; ring

theorem drift_scale (t : ℝ) (a : Cov) : drift (t • a) = t • drift a := by
  ext; simp only [drift,lap,Pi.smul_apply,smul_eq_mul,Fintype.sum_bool]; ring

theorem kform_sub (F : Domain) (a b : Cov) (v f : Cell → ℝ) :
    kernelForm F (a-b) v f = kernelForm F a v f - kernelForm F b v f := by
  simp only [kernelForm,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem kform_add (F : Domain) (a b : Cov) (v f : Cell → ℝ) :
    kernelForm F (a+b) v f = kernelForm F a v f + kernelForm F b v f := by
  simp only [kernelForm,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem kform_scale (F : Domain) (t : ℝ) (a : Cov) (v f : Cell → ℝ) :
    kernelForm F (t • a) v f = t * kernelForm F a v f := by
  simp only [kernelForm,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm t]

end Nematic.Response
