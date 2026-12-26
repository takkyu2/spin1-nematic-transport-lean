module

public import Nematic.WireGram
public import Nematic.ReflectionLaw

/-!
# Reflection kernels with arbitrary contractions of shared colour indices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Diagram


open RP

def pixel (x : ℕ) : Cell := (↑(x%32),↑(x/64%16))

def projectSite (back : Bool) (x : ℕ) :=
  64*(x/64%16) + if back then 31-x%32 else 32+x%32

def projected (back : Bool) (a : Drawing) : Drawing :=
  let w := a.arrows.map fun z => (projectSite back z.1,z.2)
  ⟨a.n, if back then w else dagger w⟩

def face (p : Paint) (w : Wires) : Word Cell :=
  w.map fun z => (pixel z.1,p z.2.1,p z.2.2)

theorem face_north (p : Paint) (w : Wires) : north (face p w) := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  exact Int.natCast_nonneg _

theorem site_front (x : ℕ) : site (projectSite false x) = (32,0) + pixel x := by
  ext <;> simp [site,pixel,projectSite] <;> omega

theorem site_back (x : ℕ) : site (projectSite true x) = (32,0) + reflect (pixel x) := by
  ext <;> simp [site,pixel,projectSite,reflect] <;> omega

theorem front (p : Paint) (a : Drawing) :
    adjW (colours p (projected false a).arrows) =
      relabel ((32,0) + ·) (face p a.arrows) := by
  simp only [projected,Bool.false_eq_true,ite_false,dagger_colours,adjW_adjW]
  simp [colours,site_front,relabel,face,Function.comp_def]

theorem back (p : Paint) (a : Drawing) :
    colours p (projected true a).arrows =
      relabel ((32,0) + ·) (relabel reflect (face p a.arrows)) := by
  simp [projected,colours,site_back,relabel,face,Function.comp_def]

variable {ω : State} {u : ℝ} {ι : Type} [Fintype ι]

theorem reflected_nn (ht : 0 ≤ 1-2*u) (hu : 0 ≤ u) (h : Minimizes (-u) 1 ω)
    (r : ℕ) (a : ι → Drawing) (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j * kernel ω r (projected false (a i)) (projected true (a j)) := by
  let I := Σ i, Fin (a i).n → C
  let F (p : Paint) : Packet :=
    ⟨I,Finset.univ,fun i => x i.1,
      fun i => face (glue r p (fill i.2)) (a i.1).arrows,fun i _ => face_north _ _⟩
  have hp : 0 ≤ run r fun p => Packet.pairing ω (F p) (F p) :=
    Finset.sum_nonneg fun _ _ => reflect_pos ht hu h _
  have he (i j : ι) :
      kernel ω r (projected false (a i)) (projected true (a j)) =
      run r fun p => ∑ y : Fin (a i).n → C, ∑ z : Fin (a j).n → C,
        (ω (face (glue r p (fill y)) (a i).arrows ++
          relabel reflect (face (glue r p (fill z)) (a j).arrows))).re := by
    rw [kernel_eq]
    change (run r fun p => ∑ y : Fin (a i).n → C, ∑ z : Fin (a j).n → C,
      (ω (adjW (colours (glue r p (fill y)) (projected false (a i)).arrows) ++
      colours (glue r p (fill z)) (projected true (a j)).arrows)).re) = _
    simp only [front,back,← relabel_append,h.1.2]
  simp only [he,run,Finset.mul_sum]
  simp only [run,Packet.pairing,I,F,Fintype.sum_sigma] at hp
  refine hp.trans_eq ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2
    ext p
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

end Nematic.Diagram
