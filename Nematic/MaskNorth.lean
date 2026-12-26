module

public import Nematic.MaskPair

/-!
# Exact ledger of ordinary and reflected one-site tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Mask

open Finset Spectral
open RP


def right (m : Bool) (z : Cell) := if m then (8,0) + z else z

def folded (m : Bool) (p : Wave) : Wave × Wave :=
  (p.map fun x => (right m (secondSite m x.1),x.2),
   p.map fun x => (right m x.1,x.2))

def tests (m : Bool) (a : List Wave) := a.map (folded m)

theorem unfold_map {I : Type} (s : List I) (f : I → ℝ) :
    (s.map f).sum = ∑ i : Fin s.length, f (s.get i) := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [Fin.sum_univ_succ]

theorem shifts (m : Bool) (x y : Cell) : right m x - right m y = x-y := by
  cases m <;> simp [right]

theorem flat_eval {I : Type} (s : List I) (f : I → List ℝ) :
    (s.flatMap f).sum = (s.map fun i => (f i).sum).sum := by
  induction s <;> simp_all

theorem fold_eval (m : Bool) (p : Wave) (f : Cell → ℝ) :
    eval f (cross (folded m p).1 (folded m p).2) =
      ∑ i : Fin p.length, ∑ j : Fin p.length,
        (p.get i).2 * ((p.get j).2:ℝ) *
          f (secondSite m (p.get j).1 - (p.get i).1) := by
  rw [sum_comm]
  simp only [eval,cross,folded,List.flatMap_map,List.map_flatMap,List.map_map,
    Function.comp_def,flat_eval,merge,shifts,Int.cast_mul]
  rw [unfold_map]
  refine sum_congr rfl fun i _ => ?_
  rw [unfold_map]
  exact sum_congr rfl fun j _ => by ring

variable {m t : Bool} {a : List Wave} {p : Wave} {J : ℝ} {ω : State} {w : ℕ}

theorem read_digit {z : Fans} (h : agree w Prod.fst Prod.snd z p = true) (f : Cell → ℝ) :
    eval f (collect Prod.fst Prod.snd z) = eval f p := by
  let A := fun x => ContinuousMap.const Zone (f x)
  have he (q : Wave) : field A q 1 = eval f q := by
    induction q with
    | nil => simp
    | cons x q ih => simp [A, field_cons,ih]
  rw [← he,← he,agree_field h A]

def source (ω : State) (m t : Bool) (x : Cell) := factor m t * base ω t 0 x

def approved (m : Bool) (w : ℕ) (a : List Wave) (p : Wave) :=
  decide (∀ q ∈ a, ∀ x ∈ q, 0 ≤ x.1.1) &&
    agree w Prod.fst Prod.snd (tests m a) p

theorem north_pos (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (t : Bool) (hp : approved m w a p = true) :
    0 ≤ eval (source ω m t) p := by
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq] at hp
  rw [← read_digit hp.2]
  have hn := hp.1
  clear hp
  induction a with
  | nil => simp [collect,tests]
  | cons z a ih =>
    have hz := reflection_test h ht hu m t (fun i => (z.get i).1) (fun i => (z.get i).2)
      (fun i => hn z List.mem_cons_self _ (List.get_mem _ i))
    have hm : 0 ≤ eval (source ω m t) (cross (folded m z).1 (folded m z).2) := by
      rw [fold_eval]; exact hz
    specialize ih (fun q hq => hn q (List.mem_cons_of_mem _ hq))
    simpa only [eval,collect,tests,List.map_cons,List.flatMap_cons,List.map_append,
      List.sum_append] using add_nonneg hm ih

end Nematic.Mask
