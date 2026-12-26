module

public import Nematic.WireGram

/-!
# Exchange and singlet projections on the nearest-neighbour star
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Diagram


def pair (x y : ℕ) : Drawing := ⟨2,[(x,0,1),(y,0,1)]⟩
def swap (x y : ℕ) : Drawing := ⟨2,[(x,0,1),(y,1,0)]⟩
def empty : Drawing := ⟨0,[]⟩

theorem run_two (f : C → C → ℝ) :
    (run 2 fun x => f (x 0) (x 1)) = ∑ i, ∑ j, f i j := by
  rw [run_succ _ 1,run_succ _ 0,run_zero]
  simp

theorem pair_value (ω : State) (x y : ℕ) :
    expect ω (pair x y) = repaintMean ω (site x) (site y) :=
  run_two (fun i j => (ω [(site x,i,j),(site y,i,j)]).re)

theorem swap_value (ω : State) (x y : ℕ) :
    expect ω (swap x y) = transMean ω (site x) (site y) :=
  run_two (fun i j => (ω [(site x,i,j),(site y,j,i)]).re)

variable {ω : State}

theorem empty_value (h : Local ω) : expect ω empty = 1 := by
  simp [expect,empty,value,colours,h.unit]

theorem diff_nn (h : Local ω) (a b : Drawing) :
    2 * kernel ω 0 a b ≤ kernel ω 0 a a + kernel ω 0 b b := by
  have he := kernel_nn h 0 (fun i : Bool => if i then a else b)
    (fun i => if i then (1:ℝ) else -1)
  simp [kernel_symm h 0 b a] at he
  linarith only [he]

theorem link (ht : TI ω) (hs : PointGroup.Symmetric ω)
    {a b v : Drawing} {d : ℕ} (r : Receipt)
    (he : check (product 0 a b) r = some (d,v)) :
    kernel ω 0 a b = d * expect ω v :=
  check_spec ht hs _ _ he

def branch (i : Fin 4) := ![66,64,129,1] i
def sing (i : Fin 4) := pair 65 (branch i)
def copied (i j : Fin 4) : Drawing :=
  ⟨4,[(branch i,0,1),(branch j,1,0),(65,2,3),(branch j,2,3)]⟩

def arm (i : Fin 4) : Receipt :=
  ⟨2,[],false,![⟨false,false,false,(-1,-1)⟩,⟨false,false,false,(0,-1)⟩,
    ⟨true,false,false,(-1,-1)⟩,⟨true,false,false,(0,-1)⟩] i⟩

theorem unit_unit (ht : TI ω) (hs : PointGroup.Symmetric ω) :
    kernel ω 0 empty empty = 1 := by
  have e : kernel ω 0 empty empty = ↑(1:ℕ) * expect ω empty :=
    link ht hs ⟨0,[],false,ident⟩ (by decide +kernel)
  simpa [empty_value ht.1] using e

theorem unit_sing (ht : TI ω) (hs : PointGroup.Symmetric ω) (i : Fin 4) :
    kernel ω 0 empty (sing i) = expect ω (pair 0 1) := by
  have e : check (product 0 empty (sing i)) (arm i) = some (1,pair 0 1) := by
    fin_cases i <;> decide +kernel
  simpa using link ht hs (arm i) e

theorem sing_sing (ht : TI ω) (hs : PointGroup.Symmetric ω) (i : Fin 4) :
    kernel ω 0 (sing i) (sing i) = 3 * expect ω (pair 0 1) := by
  let r := { arm i with swaps := [(0,1),(1,2)] }
  have e : check (product 0 (sing i) (sing i)) r = some (3,pair 0 1) := by
    unfold r
    fin_cases i <;> decide +kernel
  simpa using link ht hs r e

theorem copied_copied (ht : TI ω) (hs : PointGroup.Symmetric ω) (i j : Fin 4) (hij : i ≠ j) :
    kernel ω 0 (copied i j) (copied i j) = 3 * expect ω (pair 0 1) := by
  let r := { arm j with swaps := [(0,3),(1,2)] }
  have e : check (product 0 (copied i j) (copied i j)) r = some (3,pair 0 1) := by
    unfold r
    fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel
  simpa using link ht hs r e


theorem sing_copied (ht : TI ω) (hs : PointGroup.Symmetric ω) (i j : Fin 4) (hij : i ≠ j) :
    kernel ω 0 (sing i) (copied i j) = 3 * kernel ω 0 (sing i) (sing j) := by
  let r : Receipt := ⟨3,[(0,3)],false,ident⟩
  have e : check (product 0 (sing i) (copied i j)) r =
      some (3,norm (product 0 (sing i) (sing j))) := by
    unfold r
    fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel
  simpa [norm_spec ht.1,kernel] using link ht hs r e

theorem sing_mix (ht : TI ω) (hs : PointGroup.Symmetric ω) (i j : Fin 4) :
    kernel ω 0 (sing i) (sing j) ≤
      (if i = j then 2 * expect ω (pair 0 1) else 0) + expect ω (pair 0 1) := by
  split
  next h => subst j; rw [sing_sing ht hs]; linarith
  next h =>
    have e := diff_nn ht.1 (sing i) (copied i j)
    rw [sing_sing ht hs,copied_copied ht hs i j h,sing_copied ht hs i j h] at e
    linarith

theorem star (ht : TI ω) (hs : PointGroup.Symmetric ω) :
    expect ω (pair 0 1) ≤ 3/2 := by
  have e := kernel_nn ht.1 0 (fun i : Option (Fin 4) => i.elim empty sing)
    (fun i => i.elim (-6) (fun _ => 1))
  have hc (i : Fin 4) : kernel ω 0 (sing i) empty = expect ω (pair 0 1) :=
    (kernel_symm ht.1 0 _ _).trans (unit_sing ht hs i)
  have hf (i : Fin 4) : ∑ j, kernel ω 0 (sing i) (sing j) ≤ 6 * expect ω (pair 0 1) := by
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => sing_mix ht hs i j)).trans ?_
    simp [Finset.sum_add_distrib]
    linarith
  have hg := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hf i)
  simp [Fintype.sum_option,unit_sing ht hs,unit_unit ht hs,hc,Finset.sum_add_distrib] at e hg
  linarith

theorem swap_one (ht : TI ω) (hs : PointGroup.Symmetric ω) :
    expect ω (swap 0 1) ≤ 1 := by
  have hs₁ : kernel ω 0 empty (swap 0 1) = ↑(1:ℕ) * expect ω (swap 0 1) :=
    link ht hs ⟨2,[],false,ident⟩ (by decide +kernel)
  have hs₂ : kernel ω 0 (swap 0 1) (swap 0 1) = ↑(1:ℕ) * expect ω empty :=
    link ht hs ⟨0,[],false,ident⟩ (by decide +kernel)
  have he := diff_nn ht.1 empty (swap 0 1)
  rw [unit_unit ht hs,hs₁,hs₂,empty_value ht.1] at he
  norm_num at he
  linarith

theorem star_corr (ht : TI ω) (hs : PointGroup.Symmetric ω) :
    5 * cBond ω false + 3 * dBond ω false ≤ 7/6 ∧
    5 * cBond ω false - 3 * dBond ω false ≤ 2/3 := by
  have hp := star ht hs
  have hx := swap_one ht hs
  rw [pair_value] at hp
  rw [swap_value] at hx
  change repaintMean ω 0 (step false) ≤ _ at hp
  change transMean ω 0 (step false) ≤ _ at hx
  unfold cBond dBond dCorr
  rw [qCorr_local ht.1]
  constructor <;> linarith

end Nematic.Diagram
