module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Ultrafilter
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spin one in the Cartesian basis

Unit lattice spacing, ℏ = 1. Each site has exactly three states. A finite
graph is given by one orientation per undirected edge. State coordinates
are moments of ordered products of single-site matrix units.
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

/-- Three Cartesian colours, numbered cyclically starting at zero. -/
abbrev C := Fin 3
abbrev Ind := C × C
abbrev Mat := Matrix C C ℂ
abbrev Config (X : Type) := X → C
abbrev Wave (X : Type) := Config X → ℂ
abbrev Op (X : Type) := Matrix (Config X) (Config X) ℂ
abbrev Word (X : Type) := List (X × Ind)
abbrev Table (X : Type) := Word X → ℂ
abbrev Bonds (X : Type) := Finset (X × X)

instance (priority := high) configFintype (X : Type) [Fintype X] : Fintype (Config X) :=
  Pi.instFintype

def relabel {X Y : Type} (f : X → Y) (w : Word X) : Word Y :=
  w.map fun z => (f z.1, z.2)

/-- The matrix unit |a⟩⟨b| at x, acting as identity on all other sites. -/
def unitOp {X : Type} (x : X) (i : Ind) : Op X :=
  Matrix.of fun σ τ => if σ x = i.1 ∧ τ = Function.update σ x i.2 then 1 else 0

def wordOp {X : Type} [Fintype X] (w : Word X) : Op X :=
  (w.map fun z => unitOp z.1 z.2).prod

def mass {X : Type} [Fintype X] (ψ : Wave X) : ℝ := ∑ σ, ‖ψ σ‖ ^ 2

def ev {X : Type} [Fintype X] (ψ : Wave X) (A : Op X) : ℂ :=
  ∑ σ, conj (ψ σ) * A.mulVec ψ σ

def pureMoments {X : Type} [Fintype X] (ψ : Wave X) (w : Word X) : ℂ :=
  ev ψ (wordOp w)

/-- All mixtures of normalized vectors on the full Hilbert space. -/
def ensembles (X : Type) [Fintype X] : Set (Table X) :=
  closedConvexHull ℝ {m | ∃ ψ : Wave X, mass ψ = 1 ∧ m = pureMoments ψ}

/-- Every finite restriction is a state, with common moments on overlaps. -/
def Local {V : Type} (ω : Table V) : Prop :=
  ∀ (X : Type) [Fintype X] (f : X ↪ V), (fun w => ω (relabel f w)) ∈ ensembles X

/-- The Cartesian spin generators, (Sᵃ)ᵦ𝚌 = −i εₐᵦ𝚌. -/
def spin (a : C) : Mat :=
  Matrix.single (a+2) (a+1) Complex.I - Matrix.single (a+1) (a+2) Complex.I

def quad (a b : C) : Mat :=
  spin a * spin b + spin b * spin a - (if a = b then (4/3 : ℂ) else 0) • (1 : Mat)

def put {X : Type} (x : X) (A : Mat) : Op X :=
  ∑ i : Ind, A i.1 i.2 • unitOp x i

def dotSpin {X : Type} [Fintype X] (x y : X) : Op X :=
  ∑ a, put x (spin a) * put y (spin a)

/-- No additive energy shift. Each bond is counted once. -/
def hamiltonian {X : Type} [Fintype X] (J K : ℝ) (E : Bonds X) : Op X :=
  ∑ e ∈ E, ((J : ℂ) • dotSpin e.1 e.2 - (K : ℂ) • dotSpin e.1 e.2 ^ 2)

/-- Minus the physical energy on one bond, in matrix-unit coordinates. -/
def gain {X : Type} (J K : ℝ) (m : Table X) (x y : X) : ℝ :=
  K * (m []).re + ∑ a : C, ∑ b : C,
    (-J * (m [(x,a,b),(y,b,a)]).re + (K+J) * (m [(x,a,b),(y,a,b)]).re)

def score {X : Type} (J K : ℝ) (E : Bonds X) (m : Table X) : ℝ :=
  ∑ e ∈ E, gain J K m e.1 e.2

def Simple {X : Type} (E : Bonds X) : Prop :=
  ∀ e ∈ E, e.1 ≠ e.2 ∧ e.swap ∉ E

def Ground {X : Type} [Fintype X] (J K : ℝ) (E : Bonds X) (m : Table X) : Prop :=
  m ∈ ensembles X ∧ ∀ n ∈ ensembles X, score J K E n ≤ score J K E m

/-- Finite graphs need only agree locally. The map labels fixed sites in the box. -/
structure Box (V : Type) where
  X : Type
  finite : Fintype X
  p : V → X
  edges : Bonds X

attribute [instance] Box.finite

def incident {X : Type} (E : Bonds X) (x : X) :=
  E.filter fun e => e.1 = x ∨ e.2 = x

/-- Zero temperature in each finite graph, then convergence on every local word. -/
def Limit {V : Type} (J K : ℝ) (B : ℕ → Box V) (ω : Table V) : Prop :=
  ∃ m : ∀ n, Table (B n).X, (∀ n, Ground J K (B n).edges (m n)) ∧
    Tendsto (fun n w => m n (relabel (B n).p w)) atTop (𝓝 ω)

abbrev Cell := ℤ × ℤ
abbrev Coord (L : ℕ) := ZMod (L + 3)
abbrev Site (L : ℕ) := Coord L × Coord L
abbrev State := Table Cell

def step (a : Bool) : Cell := if a then (0, 1) else (1, 0)
def project (L : ℕ) (x : Cell) : Site L := (x.1, x.2)

abbrev torus (L : ℕ) : Box Cell where
  X := Site L
  finite := inferInstance
  p := project L
  edges := Finset.univ.image fun z : Site L × Bool => (z.1, z.1 + project L (step z.2))

def Bulk (J K : ℝ) (ω : State) : Prop :=
  ∃ L : ℕ → ℕ, Tendsto L atTop atTop ∧ (∀ n, Even (L n + 3)) ∧ Limit J K (torus ∘ L) ω

def TI (ω : State) : Prop :=
  Local ω ∧ ∀ x : Cell, ∀ w, ω (relabel (x + ·) w) = ω w

def densityEnergy (J K : ℝ) (ω : State) : ℝ := -∑ a, gain J K ω 0 (step a)

def Minimizes (J K : ℝ) (ω : State) : Prop :=
  TI ω ∧ ∀ η, TI η → densityEnergy J K ω ≤ densityEnergy J K η

def two {X : Type} (ω : Table X) (x y : X) (A B : Mat) : ℂ :=
  ∑ i : Ind, ∑ j : Ind, A i.1 i.2 * B j.1 j.2 * ω [(x,i),(y,j)]

def tensor (ω : State) (x y : Cell) : ℝ :=
  ∑ a : C, ∑ b : C, (two ω x y (quad a b) (quad a b)).re

def window (ω : State) (F : Finset Cell) : ℝ :=
  (∑ x ∈ F, ∑ y ∈ F, tensor ω x y) / (F.card : ℝ)^2

def square (L : ℕ) : Finset Cell :=
  Finset.univ.image (fun x : Site L => ((x.1.val : ℤ), (x.2.val : ℤ)))

/-- Infimum over nonempty finite windows. The box limit is part of the specification. -/
def bragg (ω : State) := sInf {r | ∃ F : Finset Cell, F.Nonempty ∧ r = window ω F}

abbrev Joint (V : Type) := Word V → List Ind → ℂ

def axis (p : ℝ) (n : C → ℝ) (i : Ind) : ℂ :=
  ↑((if i.1=i.2 then (1-p)/3 else 0) + p * n i.1 * n i.2)

def ModelFaithfulness : Prop :=
  (∀ a : C, (spin a)ᴴ = spin a) ∧ (∑ a : C, spin a * spin a) = (2 : Mat) ∧
  (∀ a b : C, spin a * spin b = (if a=b then (1 : Mat) else 0) - Matrix.single b a 1 ∧
    quad a b = (if a=b then (2/3 : ℂ) else 0) • (1 : Mat) -
      Matrix.single a b 1 - Matrix.single b a 1) ∧
  (∀ L, Simple (torus L).edges ∧ (torus L).edges.card = (L+3)^2 * 2 ∧
    (square L).card = (L+3)^2 ∧ ∀ x, (incident (torus L).edges x).card ≤ 4) ∧
  ∀ (X : Type) [Fintype X] (E : Bonds X), Simple E → ∀ J K : ℝ,
    (hamiltonian J K E).IsHermitian ∧
    ∀ ψ, score J K E (pureMoments ψ) = -(ev ψ (hamiltonian J K E)).re

/-- Ground states and subsequences exist, and the minimization value is attained. -/
def Nonvacuity : Prop :=
  ∀ J K : ℝ, (∀ (X : Type) [Fintype X] (E : Bonds X),
    ∃ ψ, mass ψ = 1 ∧ Ground J K E (pureMoments ψ)) ∧
    (∀ (V : Type) [Countable V] (B : ℕ → Box V),
      ∃ (u : ℕ → ℕ) (ω : Table V), StrictMono u ∧ Limit J K (B ∘ u) ω) ∧
    (∃ ω, Bulk J K ω) ∧ (∃ ω, Minimizes J K ω)

/-- All even periodic box limits are translation-invariant energy-density minimizers. -/
def Periodic : Prop :=
  ∀ J K : ℝ, 0 < K → -1 < J/K → J/K < 0 → ∀ ω, Bulk J K ω → Minimizes J K ω

/-- Existence and normalization of the tensor limit, including both off-diagonal entries. -/
def BraggIntensity : Prop :=
  ∀ ω, TI ω → 0 ≤ bragg ω ∧ (∀ F : Finset Cell, F.Nonempty → bragg ω ≤ window ω F) ∧
    Tendsto (fun L => window ω (square L)) atTop (𝓝 (bragg ω))

open MeasureTheory Matrix

/- Averages of the same state on every sequence of expanding squares. -/

def volume (L : ℕ) : ℝ := Fintype.card (Site L)
def liftSite (L : ℕ) : Site L ↪ Cell where
  toFun x := (x.1.val, x.2.val)
  inj' := by
    intro x y h
    exact Prod.ext (ZMod.val_injective _ (Int.ofNat_inj.mp (congrArg Prod.fst h)))
      (ZMod.val_injective _ (Int.ofNat_inj.mp (congrArg Prod.snd h)))

section
variable {X Y : Type} [Fintype X]

def inPatch (F : Finset X) : F ↪ X := Function.Embedding.subtype _
def letter {X : Type} (x : X) (a b : C) : Word X := [(x,a,b)]
def matrixList {X : Type} (σ τ : Config X) (l : List X) : Word X :=
  l.flatMap fun x => letter x (σ x) (τ x)
def matrixWord (σ τ : Config X) := matrixList σ τ (Finset.univ.toList)
def moment (m : Table X) (A : Op X) := ∑ σ, ∑ τ, A σ τ * m (matrixWord σ τ)
def pull (f : X ↪ Y) (m : Table Y) : Table X := fun w => m (relabel f w)
abbrev RMat := Matrix C C ℝ
def Frame (R : RMat) := Rᵀ * R = 1
def entry (R : RMat) (a i : Ind) : ℂ := ↑(R a.1 i.1 * R a.2 i.2)
def turn (R : RMat) (m : Table X) : Table X
  | [] => m []
  | (x,a)::w => ∑ i, entry R a i * turn R (fun v => m ((x,i)::v)) w
end

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def block (L : ℕ) (f : Site L → E) : E := ∑ i, (volume L)⁻¹ • f i
def sample (L : ℕ) (f : Cell → E) : E :=
  block L fun i => block L fun j => f (liftSite L j - liftSite L i)
end

namespace OrderMean

def Expands (U : Ultrafilter ℕ) := (U : Filter ℕ) ≤ atTop
def avg (U : Ultrafilter ℕ) (f : Cell → ℂ) : ℂ :=
  limUnder (U : Filter ℕ) (fun L => sample L f)
def joint (U : Ultrafilter ℕ) (ω : State) (w : Word Cell) : List Ind → ℂ
  | [] => ω w
  | i::l => avg U (fun x => joint U ω (w ++ [(x,i)]) l)
abbrev Axes := {z : ℝ × (C → ℝ) // z.1 ∈ Set.Icc (0:ℝ) 1 ∧ (∑ i, z.2 i ^ 2) = 1}
def mon (z : Axes) (l : List Ind) := ((l.map (axis z.val.1 z.val.2)).prod).re
def Law (M : Joint Cell) (μ : Measure Axes) :=
  IsProbabilityMeasure μ ∧ ∀ l : List Ind, (M [] l).re = ∫ z, mon z l ∂μ
def Isotropic (ω : State) := ∀ R : RMat, Frame R → turn R ω = ω
end OrderMean

namespace Patch
variable {F : Finset Cell}

abbrev Link := Cell × Bool
def tip (e : Link) := e.1 + step e.2
def out (F : Finset Cell) := F ×ˢ (Finset.univ : Finset Bool)
def back (e : Link) : Link := (e.1 - step e.2,e.2)
def links (F : Finset Cell) := out F ∪ (out F).image back
def region (F : Finset Cell) := F ∪ ((links F).image Prod.fst ∪ (links F).image tip)
def edge (e : links F) : region F × region F :=
  (⟨e.val.1,Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ e.property))⟩,⟨tip e.val,Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ e.property))⟩)
def bonds (F : Finset Cell) : Bonds (region F) := (links F).attach.image edge
end Patch

end Nematic

namespace SpinKubo
variable {ι : Type*} [Fintype ι]

def line (ν t : ℝ) := ν^2 / (ν^2 + t)
def transform (w t : ι → ℝ) (ν : ℝ) : ℝ := ∑ i, w i * line ν (t i)
end SpinKubo

namespace Nematic

open MeasureTheory Matrix OrderMean
namespace Response
open Patch SpinKubo
open scoped InnerProductSpace

/- Compress the local commutator generator to operators on D. -/
section
variable {X : Type} [Fintype X]

def delta (H : Op X) : Op X →ₗ[ℂ] Op X where
  toFun F := H*F-F*H
  map_add' _ _ := by simp only [Matrix.mul_add,Matrix.add_mul,add_sub_add_comm]
  map_smul' _ _ := by simp only [Matrix.smul_mul,Matrix.mul_smul,smul_sub,RingHom.id_apply]
def interior (S : X → Prop) : Submodule ℂ (Op X) where
  carrier := {F | ∀ x, ¬ S x → ∀ i, Commute F (unitOp x i)}
  add_mem' := fun ha hb x hx i => (ha x hx i).add_left (hb x hx i)
  zero_mem' := fun _ _ _ => Commute.zero_left _
  smul_mem' := fun c _ ha x hx i => (ha x hx i).smul_left c
structure Modes (m : Table X) (H : Op X) (S : X → Prop) (n : ℕ)
    (E : Fin n → ℝ) (a : Op X → Fin n → ℂ) : Prop where
  nonneg : ∀ i, 0 ≤ E i
  full : ∀ f, ∃ F ∈ interior S, a F = f
  inner : ∀ F ∈ interior S, ∀ G, moment m (Fᴴ*G) = ∑ i, conj (a F i) * a G i
  act : ∀ F ∈ interior S, ∀ i, a (delta H F) i = (E i : ℂ) * a F i
end

abbrev Domain := Finset Cell
abbrev Space (D : Domain) := ↥(region D)
abbrev core (D : Domain) (x : Space D) := x.val ∈ D
def rho (D : Domain) (ω : State) := pull (inPatch (region D)) ω
def energy (D : Domain) (J : ℝ) := hamiltonian J 1 (bonds D)
def site (D : Domain) (x : Cell) (i : Ind) : Op (Space D) :=
  if h : x ∈ region D then unitOp ⟨x,h⟩ i else 0
def localOp (D : Domain) (x : Cell) (A : Mat) : Op (Space D) :=
  ∑ i : Ind, A i.1 i.2 • site D x i
def lab (D : Domain) (w : Word Cell) : Op (Space D) :=
  (w.map fun z => site D z.1 z.2).prod
abbrev Channel := Bool × Ind
def ends (e : Link) (j : Channel) : Word Cell :=
  [(e.1,j.2),(tip e,if j.1 then j.2.swap else j.2)]
def coupling (J : ℝ) (j : Channel) : ℂ := if j.1 then (J:ℂ) else -(1+J:ℂ)
def piece (D : Domain) (J : ℝ) (e : Link) :=
  ∑ j, coupling J j • lab D (ends e j)
def number {X : Type} [Fintype X] (m : Table X) (F G : Op X) :=
  (moment m (delta F G)).re
def generator (a : C → ℝ) : Mat := ∑ i, (a i : ℂ) • spin i
abbrev Spatial := ℝ × ℝ
def UnitDir (e : Spatial) := e.1^2 + e.2^2 = 1
def coord (e : Spatial) (z : Cell) := e.1 * (z.1:ℝ) + e.2 * (z.2:ℝ)
def wave (e : Spatial) (p : ℝ) (x : Cell) := Real.cos (p * coord e x)
def sine (e : Spatial) (p : ℝ) (x : Cell) := Real.sin (p * coord e x)
abbrev Fields := (D : Domain) → Cell → Op (Space D)
def place (A : Mat) : Fields := fun D x => localOp D x A
def probe (F : Domain) (f : Cell → ℝ) (V : Fields) (D : Domain) :=
  ∑ x ∈ F, (f x : ℂ) • V D x
structure BasisOn (J : ℝ) (ω : State) (D : Domain) where
  n : ℕ
  E : Fin n → ℝ
  a : Op (Space D) → Fin n → ℂ
  good : Modes (rho D ω) (energy D J) (core D) n E a
abbrev Sections (J : ℝ) (ω : State) := (D : Domain) → BasisOn J ω D
def weight {n : ℕ} (E : Fin n → ℝ) (s : Fin n → ℂ) := fun i => 2*E i*‖s i‖^2
def squares {n : ℕ} (E : Fin n → ℝ) := fun i => E i ^ 2

/- At each positive frequency, exhaust the lattice, then the spatial
window, then let the wave number decrease to zero. -/
variable {J : ℝ} {ω : State}

def strengths (s : Sections J ω) (A : Mat) (e : Spatial) (p : ℝ) (L : ℕ) (D : Domain)
    (i : Fin (s D).n) :=
  let w (f : Cell → ℝ) := weight (s D).E ((s D).a (probe (square L) f (place A) D)) i
  (volume L)⁻¹ * (w (wave e p) + w (sine e p)) / p^2
def finite (s : Sections J ω) (A : Mat) (e : Spatial) (p : ℝ) (L : ℕ) (D : Domain) :=
  transform (strengths s A e p L D) (squares (s D).E)
def windowCurve (s : Sections J ω) (A : Mat) (e : Spatial) (p : ℝ) (L : ℕ) (ν : ℝ) :=
  limUnder atTop fun D => finite s A e p L D ν
def planeCurve (s : Sections J ω) (A : Mat) (e : Spatial) (p ν : ℝ) :=
  limUnder atTop fun L => windowCurve s A e p L ν
def optical (s : Sections J ω) (a : C → ℝ) (e : Spatial) (ν : ℝ) :=
  limUnder (𝓝[>] (0:ℝ)) fun p => planeCurve s (generator a) e p ν
def drude (s : Sections J ω) (a : C → ℝ) (e : Spatial) :=
  limUnder (𝓝[>] (0:ℝ)) (optical s a e)

section
variable {ι : Type} [Fintype ι]
def blend (u : ι → ℝ) (T : ι → Fields) : Fields := fun D z => ∑ i, (u i : ℂ) • T i D z
end

def hopping (J : ℝ) (b : Bool) : Fields := fun D x => piece D J (x,b)
def flux (J : ℝ) (S : Mat) (b : Bool) : Fields := fun D x =>
  delta (hopping J b D x) (place S D x)
def corr (ω : State) (V W : Fields) (z : Cell) :=
  limUnder (atTop : Filter Domain) fun D => number (rho D ω) (V D z) (W D 0)
def axisWeight (e : Spatial) (b : Bool) := coord e (step b)
def current (J : ℝ) (S : Mat) (e : Spatial) : Fields :=
  fun D z => Complex.I • blend (axisWeight e) (flux J S) D z
def stiffnessBond (J : ℝ) (ω : State) (S : Mat) (b : Bool) :=
  corr ω (place S) (flux J S b) 0
def diamagnetic (J : ℝ) (ω : State) (S : Mat) (e : Spatial) :=
  ∑ b, (axisWeight e b)^2 * stiffnessBond J ω S b
def growing : Filter (ℕ × Domain) := (atTop : Filter ℕ).curry atTop
def uniformTest (V : Fields) (L : ℕ) (D : Domain) :=
  probe (square L) (fun _ => 1) V D
def uniformWeights (s : Sections J ω) (V : Fields) (t : ℕ × Domain) :=
  fun i => (volume t.1)⁻¹ * weight (s t.2).E ((s t.2).a (uniformTest V t.1 t.2)) i
def kubo (s : Sections J ω) (a : C → ℝ) (e : Spatial) (ν : ℝ) (t : ℕ × Domain) :=
  diamagnetic J ω (generator a) e -
    ∑ i, uniformWeights s (current J (generator a) e) t i / (ν^2 + (s t.2).E i ^ 2)

def cross (a n : C → ℝ) (i : C) := a (i+1)*n (i+2) - a (i+2)*n (i+1)
def gainAxis (a : C → ℝ) (z : Axes) := 2 * z.val.1^2 * ∑ i, cross a z.val.2 i ^ 2
def basisDir (j i : C) : ℝ := if i = j then 1 else 0
def bA (ω : State) := bragg ω / 20

def OpticalFormula : Prop :=
  ∀ (J K : ℝ) (ω : State), 0 < K → -1/2 ≤ J/K → J/K < 0 →
    Bulk J K ω ∨ Minimizes J K ω →
    Nonempty (Sections (J/K) ω) ∧
    ∀ (s t : Sections (J/K) ω) (a : C → ℝ) (e : Spatial),
      (∀ ν : ℝ, 0 < ν →
        (∀ p : ℝ, 0 < p →
          (∀ L : ℕ, Tendsto (fun D => finite s (generator a) e p L D ν) atTop
            (𝓝 (windowCurve s (generator a) e p L ν))) ∧
          Tendsto (fun L => windowCurve s (generator a) e p L ν) atTop
            (𝓝 (planeCurve s (generator a) e p ν))) ∧
        Tendsto (fun p => planeCurve s (generator a) e p ν) (𝓝[>] 0) (𝓝 (optical s a e ν)) ∧
        Tendsto (kubo s a e ν) growing (𝓝 (optical s a e ν)) ∧ optical s a e ν = optical t a e ν) ∧
      drude s a e = drude t a e ∧ 0 ≤ drude s a e ∧
      Tendsto (optical s a e) (𝓝[>] 0) (𝓝 (drude s a e)) ∧
      ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Iic 0) = 0 ∧
        ∀ ν, 0 < ν → optical s a e ν = drude s a e + ∫ E, ν^2/(ν^2+E^2) ∂μ

def Transport : Prop :=
  ∀ (J K : ℝ) (ω : State), 0 < K → -1/2 ≤ J/K → J/K < 0 →
    Bulk J K ω ∨ Minimizes J K ω →
    Minimizes J K ω ∧ Nonempty (Sections (J/K) ω) ∧
    ∀ (U : Ultrafilter ℕ), Expands U →
      (∃ μ, Law (joint U ω) μ) ∧
      ∀ μ, Law (joint U ω) μ →
        bragg ω = 8/3 * (∫ z, z.val.1^2 ∂μ) ∧
        ∀ (s : Sections (J/K) ω) (e : Spatial), UnitDir e →
          30*bA ω ≤ ∑ i, drude s (basisDir i) e ∧
          ∀ a : C → ℝ, (∫ z, gainAxis a z ∂μ) ≤ drude s a e ∧
            (Isotropic ω → (∑ i, a i^2) = 1 → 10*bA ω ≤ drude s a e)
end Response

namespace Velocity
open Response

def spinCorr (ω : State) (z : Cell) := ∑ a : C, two ω 0 z (spin a) (spin a)
def dir (ω : State) (a b : C → ℝ) (z : Cell) := two ω 0 z (generator a) (generator b)
def separation (x : Cell) := max x.1.natAbs x.2.natAbs

def SpinDecay :=
  ∀ (J K : ℝ), 0 < K → -1/2 ≤ J/K → J/K < 0 →
  ∀ ω, Bulk J K ω ∨ Minimizes J K ω →
    ∀ x, 2 ≤ separation x → ‖spinCorr ω x‖ ≤ (5500:ℝ)/separation x

def DirectionalDecay :=
  ∀ (J K : ℝ), 0 < K → -1/2 ≤ J/K → J/K < 0 →
    ∀ ω, Bulk J K ω ∨ Minimizes J K ω →
      ∀ a b : C → ℝ, (∑ i, a i ^ 2) = 1 → (∑ i, b i ^ 2) = 1 →
        ∀ x, 2 ≤ separation x → ‖dir ω a b x‖ ≤ (5500:ℝ)/separation x
end Velocity

namespace Loops
open Response

/- Time zero is attached to the last layer. True exchanges sites,
false joins the two lower and the two upper endpoints separately. -/
variable {X : Type} {E : Bonds X} {n : ℕ}

abbrev Event {X : Type} (E : Bonds X) := ↥E × Bool
abbrev History {X : Type} (E : Bonds X) (n : ℕ) := Fin n → Event E
abbrev Node (X : Type) (n : ℕ) := Fin (n+1) × X
def left (e : Event E) := e.1.val.1
def right (e : Event E) := e.1.val.2
inductive Arc (w : History E n) : Node X n → Node X n → Prop where
  | close (x : X) : Arc w (0,x) (Fin.last n,x)
  | straight (t : Fin n) (x : X) (hx : x ≠ left (w t)) (hy : x ≠ right (w t)) :
      Arc w (t.castSucc,x) (t.succ,x)
  | crossL (t : Fin n) (h : (w t).2 = true) :
      Arc w (t.castSucc,left (w t)) (t.succ,right (w t))
  | crossR (t : Fin n) (h : (w t).2 = true) :
      Arc w (t.castSucc,right (w t)) (t.succ,left (w t))
  | bottom (t : Fin n) (h : (w t).2 = false) :
      Arc w (t.castSucc,left (w t)) (t.castSucc,right (w t))
  | top (t : Fin n) (h : (w t).2 = false) :
      Arc w (t.succ,left (w t)) (t.succ,right (w t))
def Loop (w : History E n) := Quotient (Relation.EqvGen.setoid (Arc w))
def line (w : History E n) (z : Node X n) : Loop w :=
  Quotient.mk (Relation.EqvGen.setoid (Arc w)) z
instance finiteLoops [Fintype X] (w : History E n) : Fintype (Loop w) := by
  unfold Loop
  exact Fintype.ofFinite _
def joinOK (e : Event E) (σ τ : Config X) : Prop :=
  (∀ x, x ≠ left e → x ≠ right e → σ x = τ x) ∧
    if e.2 then σ (left e) = τ (right e) ∧ σ (right e) = τ (left e)
    else σ (left e) = σ (right e) ∧ τ (left e) = τ (right e)

variable [Fintype X]
def fraction (w : History E n) (γ : Loop w) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x, if line w (0,x) = γ then (1:ℝ) else 0
def slicePower (w : History E n) (k : ℕ) := ∑ γ, fraction w γ ^ k
end Loops

namespace Loops
open Response
variable {X : Type} [Fintype X] {E : Bonds X} {n : ℕ}
def vertex (e : Event E) : Op X := of fun σ τ => if joinOK e σ τ then 1 else 0
def intensity (J K : ℝ) (e : Event E) := if e.2 then -J else K+J
def drive (J K : ℝ) (E : Bonds X) := ∑ e : Event E, (intensity J K e : ℂ) • vertex e
def productRate (J K : ℝ) {n : ℕ} (w : History E n) := ∏ t, intensity J K (w t)
def order (q : ℕ) := q = 0 ∨ q = 2 ∨ q = 3
def statistic (w : History E n) (q : ℕ) := if q=0 then 1 else slicePower w q
def term (E : Bonds X) (J K β : ℝ) (q n : ℕ) :=
  (β^n / (n.factorial:ℝ)) * ∑ w : History E n,
    productRate J K w * 3^Fintype.card (Loop w) * statistic w q
def occupation (E : Bonds X) (J K β : ℝ) (q : ℕ) :=
  (∑' n, term E J K β q n) / ∑' n, term E J K β 0 n

def gibbsRe (E : Bonds X) (J K β : ℝ) (A : Op X) :=
  (∑' n : ℕ, β^n / (n.factorial:ℝ) * (A * drive J K E ^ n).trace.re) /
    ∑' n, term E J K β 0 n
def gibbs (E : Bonds X) (J K β : ℝ) (w : Word X) : ℂ :=
  ↑(gibbsRe E J K β (wordOp w)) + Complex.I *
    ↑(gibbsRe E J K β ((-Complex.I) • wordOp w))
def frozen (J K : ℝ) (M : ℕ) : Table (Site M) :=
  fun w => limUnder atTop fun β => gibbs (torus M).edges J K β w
def Sequence (J K : ℝ) (L : ℕ → ℕ) (ω : State) :=
  Tendsto L atTop atTop ∧ (∀ n, Even (L n+3)) ∧
    Tendsto (fun n w => frozen J K (L n) (relabel (project (L n)) w)) atTop (𝓝 ω)
def slice (J K : ℝ) (q M : ℕ) :=
  limUnder atTop fun β => occupation (torus M).edges J K β q

def LoopIdentities : Prop :=
  ∀ (J K : ℝ), 0 < K → -1/2 ≤ J/K → J/K < 0 →
    (∀ M : ℕ, (∀ w, Tendsto (fun β => gibbs (torus M).edges J K β w)
        atTop (𝓝 (frozen J K M w))) ∧
      Ground J K (torus M).edges (frozen J K M) ∧
      (∀ β : ℝ, 0 ≤ β → 0 < ∑' n, term (torus M).edges J K β 0 n ∧
        ∀ q, order q → Summable (term (torus M).edges J K β q) ∧
          ∀ n, 0 ≤ term (torus M).edges J K β q n) ∧
      ∀ q, q = 2 ∨ q = 3 → Tendsto (fun β => occupation (torus M).edges J K β q) atTop
        (𝓝 (slice J K q M))) ∧
    (∀ L : ℕ → ℕ, Tendsto L atTop atTop → (∀ n, Even (L n+3)) →
      ∃ u ω, StrictMono u ∧ Sequence J K (L ∘ u) ω) ∧
    ∀ (L : ℕ → ℕ) (ω : State), Sequence J K L ω → Minimizes J K ω ∧ Isotropic ω ∧
      ∀ U, Expands U → (∃ μ, Law (joint U ω) μ) ∧
        ∀ μ, Law (joint U ω) μ →
          Tendsto (slice J K 2 ∘ L) atTop (𝓝 (3*bA ω)) ∧
          3*bA ω = 2/5 * (∫ z, z.val.1^2 ∂μ) ∧
          Tendsto (slice J K 3 ∘ L) atTop (𝓝 (8/35 * ∫ z, z.val.1^3 ∂μ)) ∧
          (15/2*bA ω)*Real.sqrt (15/2*bA ω) ≤ ∫ z, z.val.1^3 ∂μ
end Loops

/-- Both off-diagonal entries are counted. The parameter is the upper endpoint of J/K. -/
def OrderedThrough (upper : ℝ) : Prop :=
  ∀ (J K : ℝ), 0 < K → -1/2 ≤ J/K → J/K ≤ upper →
    ∀ ω, Bulk J K ω ∨ Minimizes J K ω →
      let s := 1-4*(1+2*(J/K))
      1/250 + 4/25 * (s+s^2) ≤ bragg ω

/-- A lower bound for the full tensor, counting both off-diagonal entries. -/
def orderFloor (s : ℝ) := 1/80 + 1/4 * s + 7/36 * s^2

def RefinedThrough (upper : ℝ) : Prop :=
  ∀ (J K : ℝ), 0 < K → -1/2 ≤ J/K → J/K ≤ upper →
    ∀ ω, Bulk J K ω ∨ Minimizes J K ω →
      orderFloor (1-4*(1+2*(J/K))) ≤ bragg ω

def EndpointOrder : Prop :=
  ∀ (J K : ℝ), 0 < K → J/K = -1/2 →
    ∀ ω, Bulk J K ω ∨ Minimizes J K ω → 457/1000 ≤ bragg ω

/-- No choice of order law is required for the two-direction bound.
The two spatial probes need not be parallel. -/
def PairTransport : Prop :=
  ∀ (J K : ℝ), 0 < K → -1/2 ≤ J/K → J/K < 0 →
    ∀ ω, Bulk J K ω ∨ Minimizes J K ω →
      Nonempty (Response.Sections (J/K) ω) ∧
      (∃ U μ, OrderMean.Expands U ∧ OrderMean.Law (OrderMean.joint U ω) μ) ∧
      ∀ (s : Response.Sections (J/K) ω) (e f : Response.Spatial),
        Response.UnitDir e → Response.UnitDir f →
        ∀ a b : C → ℝ, (∑ i, a i^2) = 1 → (∑ i, b i^2) = 1 →
          15 * Response.bA ω * (1 - |∑ i, a i * b i|) ≤
            Response.drude s a e + Response.drude s b f

/-- Tensor intensity at the closed right endpoint, η = 1/4. -/
def TerminalOrder : Prop :=
  ∀ (J K : ℝ), 0 < K → J/K = -3/8 →
    ∀ ω, Bulk J K ω ∨ Minimizes J K ω → 631/50000 ≤ bragg ω

namespace Loops

/-- A loop covers at least a fraction δ of the time-zero slice. -/
def reaches {X : Type} [Fintype X] {E : Bonds X} {n : ℕ} (w : History E n) (δ : ℝ) : ℝ :=
  if ∃ γ, δ ≤ fraction w γ then 1 else 0

def visibleTerm {X : Type} [Fintype X] (E : Bonds X) (J K β δ : ℝ) (n : ℕ) :=
  (β^n / (n.factorial:ℝ)) * ∑ w : History E n,
    productRate J K w * 3^Fintype.card (Loop w) * reaches w δ

def chance {X : Type} [Fintype X] (E : Bonds X) (J K β δ : ℝ) :=
  (∑' n, visibleTerm E J K β δ n) / ∑' n, term E J K β 0 n

end Loops

open Response OrderMean

/-- Joint bounds for Drude response, loop moments, and the probability of a
large loop. The cooling threshold may depend on the torus. -/
def ObservableThrough (upper : ℝ) : Prop :=
  ∀ (J K : ℝ), 0 < K → -1/2 ≤ J/K → J/K ≤ upper →
    let s := 1-4*(1+2*(J/K))
    let W := orderFloor s
    let A := 3*W/20
    let B := 8/35 * (3*W/8 * Real.sqrt (3*W/8))
    1/80 ≤ W ∧
    (∀ ω, Bulk J K ω ∨ Minimizes J K ω →
      Nonempty (Sections (J/K) ω) ∧
      ∀ (s : Sections (J/K) ω) (e : Spatial), UnitDir e →
        3*W/2 ≤ ∑ i, drude s (basisDir i) e ∧
        (Isotropic ω → ∀ a : C → ℝ, (∑ i, a i^2) = 1 → W/2 ≤ drude s a e)) ∧
    (∀ L ω, Loops.Sequence J K L ω → ∃ x y : ℝ,
        Tendsto (Loops.slice J K 2 ∘ L) atTop (𝓝 x) ∧ A ≤ x ∧
        Tendsto (Loops.slice J K 3 ∘ L) atTop (𝓝 y) ∧ B ≤ y ∧
        ∀ (s : Sections (J/K) ω) (e : Spatial), UnitDir e →
          ∀ a : C → ℝ, (∑ i, a i^2) = 1 → 10*x ≤ 3*drude s a e) ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      (∀ (M : ℕ) (β : ℝ), 0 ≤ β → Summable (Loops.visibleTerm (torus M).edges J K β δ) ∧
        Loops.chance (torus M).edges J K β δ ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ ρ : ℝ, δ + (1-δ)*ρ < A ∨ δ^2 + (1-δ^2)*ρ < B →
        ∀ᶠ M : ℕ in atTop, Even (M+3) →
          ∀ᶠ β : ℝ in atTop, ρ < Loops.chance (torus M).edges J K β δ

/-- Use both time-zero moments at the same size and temperature. -/
def SliceTail : Prop :=
  ∀ (J K : ℝ), 0 < K → -1/2 ≤ J/K → J/K ≤ -3/8 →
    let W := orderFloor (1-4*(1+2*(J/K)))
    ∀ δ ρ : ℝ, 0 < δ → δ < 1 → 0 ≤ ρ →
      (1-δ)*ρ < 3*W/20 * (4/7 * Real.sqrt (3*W/8) - δ) →
      ∀ᶠ M : ℕ in atTop, Even (M+3) →
        ∀ᶠ β : ℝ in atTop, ρ < Loops.chance (torus M).edges J K β δ

/-- Two explicit choices of the covered fraction and the probability. -/
def LargeSlice : Prop :=
  ∀ (J K : ℝ), 0 < K → -1/2 ≤ J/K → J/K ≤ -3/8 →
    ∀ᶠ M : ℕ in atTop, Even (M+3) →
      ∀ᶠ β : ℝ in atTop, 1/60000 < Loops.chance (torus M).edges J K β (3/100) ∧
        1/25000 < Loops.chance (torus M).edges J K β (1/64)

def Quadrupolar (A : Mat) : Prop :=
  (∀ i j, (A i j).im = 0) ∧ (∀ i j, (A i j).re = (A j i).re) ∧
    (∑ i, (A i i).re) = 0

def quadOverlap (A B : Mat) : ℝ := ∑ i : Ind, (A i.1 i.2).re * (B i.1 i.2).re

def ComponentIntensity : Prop :=
  ∀ ω, TI ω → OrderMean.Isotropic ω → ∀ A B : Mat, Quadrupolar A → Quadrupolar B →
    (∀ x y, (two ω x y A B).re = tensor ω x y / 20 * quadOverlap A B) ∧
    Tendsto (fun L => (∑ x ∈ square L, ∑ y ∈ square L, (two ω x y A B).re) /
      ((square L).card : ℝ)^2) atTop (𝓝 (Response.bA ω * quadOverlap A B))

def BroadOrder : Prop := OrderedThrough (-3/8)

def RefinedOrder : Prop := RefinedThrough (-3/8)

def ObservableBounds : Prop := ObservableThrough (-3/8)

def Approximates {V : Type} (G : SimpleGraph V) (B : ℕ → Box V) : Prop :=
  (∀ n, Simple (B n).edges) ∧
  (∀ x y, ∀ᶠ n in atTop, (B n).p x = (B n).p y → x = y) ∧
  (∀ x y, G.Adj x y → ∀ᶠ n in atTop,
    ((B n).p x, (B n).p y) ∈ (B n).edges ∨ ((B n).p y, (B n).p x) ∈ (B n).edges) ∧
  ∃ d : ℕ, ∀ x, ∀ᶠ n in atTop, (incident (B n).edges ((B n).p x)).card ≤ d

/-- The leading word is a local test. Each further matrix unit is taken to
infinity separately, from right to left, along the same ultrafilter. -/
def remote {V : Type} (U : Ultrafilter V) (ω : Table V) (w : Word V) : List Ind → ℂ
  | [] => ω w
  | i::l => limUnder (U : Filter V) (fun x => remote U ω (w ++ [(x,i)]) l)

/-- A joint mixture with one and the same uniaxial matrix in every remote factor. -/
def Uniaxial {V : Type} (M : Joint V) : Prop :=
  M ∈ closedConvexHull ℝ {N : Joint V | ∃ (η : Table V) (p : ℝ) (n : C → ℝ),
    Local η ∧ p ∈ Set.Icc (0 : ℝ) 1 ∧ (∑ i, n i ^ 2) = 1 ∧
      ∀ w l, N w l = η w * (l.map (axis p n)).prod}

/-- Moments of a remote limit on the vector created by a finite matrix D. -/
def tested {V X : Type} [Fintype X] (M : Joint V) (f : X ↪ V) (D : Op X) (l : List Ind) : ℂ :=
  ∑ σ, ∑ τ, (Dᴴ * D) σ τ * M
    (relabel f (Finset.univ.toList.flatMap fun x => [(x,σ x,τ x)])) l

def residual (z : List Ind → ℂ) (r : Ind → ℂ) : ℝ :=
  ∑ i, (z [i.swap,i] - conj (r i) * z [i] - r i * z [i.swap] + conj (r i) * r i * z []).re

/-- Joint approximate eigenvalues on normalized local vectors. The
residual is the sum of the nine squared errors on the same vector. -/
def ApproxValue {V : Type} (M : Joint V) (r : Ind → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (X : Type) (h : Fintype X) (f : X ↪ V) (D : Op X),
    let z := @tested V X h M f D
    z [] = 1 ∧ residual z r < ε

def AxialSpectrum {V : Type} (M : Joint V) : Prop :=
  (∃ r, ApproxValue M r) ∧ ∀ r, ApproxValue M r →
    ∃ (p : ℝ) (n : C → ℝ), p ∈ Set.Icc (0:ℝ) 1 ∧ (∑ i, n i ^ 2) = 1 ∧ r = axis p n

abbrev PolynomialOp (V : Type) := List (ℂ × Word V)

def insertion {V : Type} (ω : Table V) (D F : PolynomialOp V) (x : V) (A : Mat) : ℂ :=
  (D.map fun d => (F.map fun f => d.1 * f.1 *
    ∑ i : Ind, A i.1 i.2 * ω (d.2 ++ [(x,i)] ++ f.2)).sum).sum

def NoDipole {V : Type} (ω : Table V) : Prop :=
  ∀ (D F : PolynomialOp V) (a : C), Tendsto (fun x => insertion ω D F x (spin a)) cofinite (𝓝 0)

end Nematic
