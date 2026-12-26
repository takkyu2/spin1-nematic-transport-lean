module

public import Nematic.FieldAlgebra
public import Nematic.Windows

/-!
# Translation-covariant kernels and finite support of local commutators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

variable {V W : Fields} {ω : State}

theorem Known.mean (h : Known V) (hw : TI ω) :
    ∃ b : ℂ, ∀ x, ∀ᶠ D in (atTop : Filter Domain), moment (rho D ω) (V D x) = b := by
  obtain ⟨I,fi,c,w,h⟩ := h
  refine ⟨∑ i, c i * ω (w i),fun x => ?_⟩
  filter_upwards [h x,eventually_all.mpr fun i => lab_ti hw x (w i)] with D hd he
  simp only [hd,moment_sum,moment_smul,token,he]

theorem Known.bracket (h : Known V) (g : Known W) :
    Known (fun D x => Response.delta (V D x) (W D x)) :=
  (h.mul g).sub (g.mul h)

theorem Known.kernel (h : Known V) (g : Known W) (hw : TI ω) :
    Kernel ω V W (corr ω V W) := by
  intro x y
  obtain ⟨b,hb⟩ := ((h.shift (x-y)).bracket g).mean hw
  have h0 : ∀ᶠ D in (atTop : Filter Domain), number (rho D ω) (V D (x-y)) (W D 0) = b.re := by
    simpa only [number,zero_add] using (hb 0).mono fun _ he => congrArg Complex.re he
  rw [corr,(tendsto_const_nhds.congr' (h0.mono fun _ he => he.symm)).limUnder_eq]
  simpa only [number,add_sub_cancel] using (hb y).mono fun _ he => congrArg Complex.re he

theorem lab_disjoint {w u : Word Cell} (D : Domain) (h : ∀ x ∈ sites w, x ∉ sites u) :
    Commute (lab D w) (lab D u) := by
  induction w with
  | nil => exact Commute.one_left _
  | cons z w ih =>
    simp only [sites,List.map_cons,List.toFinset_cons,Finset.forall_mem_insert] at h
    exact (lab_comm h.1 D z.2).mul_left (ih h.2)

theorem covers (F : Domain) : ∃ k, F ⊆ cube k := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0,Finset.empty_subset _⟩
  | insert z F _ ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k + z.1.natAbs + z.2.natAbs,Finset.insert_subset ?_ (hk.trans (cube_mono (by omega)))⟩
    rw [in_cube]; omega

theorem Known.short (h : Known V) (g : Known W) (hw : TI ω) :
    ∃ k, Short k (corr ω V W) := by
  have hk := h.kernel g hw
  obtain ⟨I,fi,c,w,h⟩ := h
  obtain ⟨L,fl,d,u,g⟩ := g
  let P := Finset.univ.biUnion (fun i => sites (w i))
  let Q := Finset.univ.biUnion (fun j => sites (u j))
  obtain ⟨k,hk'⟩ := covers ((Q ×ˢ P).image fun b => b.1-b.2)
  refine ⟨k,fun z hz => ?_⟩
  obtain ⟨D,he,hh,hg⟩ := ((hk z 0).and ((h z).and (g 0))).exists
  rw [sub_zero,hh,hg] at he
  rw [← he]
  apply number_zero
  apply Commute.sum_left
  intro i _
  apply Commute.smul_left
  apply Commute.sum_right
  intro j _
  apply Commute.smul_right
  apply lab_disjoint
  simp only [sites_relabel,Finset.mem_image]
  rintro x ⟨a,ha,rfl⟩ ⟨b,hb,hb'⟩
  have ha' : a ∈ P := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩
  have hb'' : b ∈ Q := Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hb⟩
  rw [zero_add] at hb'
  exact hz (hk' (Finset.mem_image.mpr ⟨(b,a),Finset.mem_product.mpr ⟨hb'',ha'⟩,
    by simp [hb']⟩))

theorem Kernel.unique {c d : Cell → ℝ} (h : Kernel ω V W c) (g : Kernel ω V W d) :
    c = d := by
  funext z
  obtain ⟨D,hc,hd⟩ := ((h z 0).and (g z 0)).exists
  simpa using hc.symm.trans hd

end Nematic.Response
