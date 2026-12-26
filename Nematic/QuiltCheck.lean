module

public import Nematic.QuiltBank

/-!
# Separate the transfer matrix checks from the stationary boundary checks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

open Crate Crate.Shape

variable {D : Type} [Fintype D] [Shape D]

abbrev Ledger (D : Type) := Bool → Slot → Pack (D × D)

namespace Bank
variable {P : Bank D} {L : Ledger D}

/-- Each row can be verified in a separate kernel declaration. -/
def LedgerOK (P : Bank D) (L : Ledger D) : Prop :=
  ∀ j x, (L j x).same (P.block j x) = true

theorem LedgerOK.read (h : P.LedgerOK L) (j : Bool) (x : Slot) (b d : D) :
    (L j x).get (b,d) = P.band.arm j x b d :=
  (Pack.same_spec (h j x) _).trans (P.block_eq j x b d)

theorem diagonal (h : P.LedgerOK L) (b d : D) :
    (∑ s, P.band.boundary b d s s) = ∑ i, (L true (i,i)).get (b,d) := by
  rw [sum_sides]
  simp only [h.read,Band.arm,Band.side,ite_true]
  exact Finset.sum_comm

variable [Pick D]

def fixedTest (P : Bank D) (L : Ledger D) :=
  loop (fun b => loop (fun d => total (fun i : Half => (L true (i,i)).get (b,d)) ==
    if pos b = pos d then P.r.get b * P.N else 0))

def check (P : Bank D) (L : Ledger D) : Bool :=
  decide (0 < total (fun a => P.r.get a * P.r.get a)) &&
    decide (0 < P.N) &&
    decide (0 < total (fun a => P.r.get a * P.R.get (a,a))) &&
    loop (fun a => decide (0 < P.r.get a)) &&
    dom P.R &&
    loop (fun s => twice (P.T.column s)) &&
    P.fixedTest L

theorem exact_of_check (h : P.LedgerOK L) (hc : P.check L = true) : P.band.Exact := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,total_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := hc
  refine ⟨h₀,h₁,h₂,fun a => of_decide_eq_true (loop_eq h₃ a),dom_spec h₄,
    fun a s b => twice_eq (loop_eq h₅ s) b a,fun b d => ?_⟩
  have hh := eq_of_beq (loop_eq (loop_eq h₆ b) d)
  rw [total_eq] at hh
  rw [diagonal h]
  by_cases e : b = d
  · rw [ite_eq_left e]
    rw [ite_eq_left (congrArg pos e)] at hh
    exact hh
  · rw [ite_eq_right e]
    have hn : pos b ≠ pos d := fun he => e (by simpa [Pick.section_eq] using congrArg (atIndex (X:=D)) he)
    rw [ite_eq_right hn] at hh
    exact hh

end Bank
end Nematic.Quilt
