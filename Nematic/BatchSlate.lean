module

public import Nematic.BeamLedger

/-!
# One check for all eight relative orientations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

open Diagram.Square Crate

variable {d e p w b k r n : ℕ} {u : Heights} {ω : State} {v : ℕ → ℝ}

def table (a : Sheet u d) (c : Sheet u e) : Table8 d e :=
  ⟨fun s => (a.line s).mm (c.line s),fun i j => (a.plane i).mm (c.plane j)⟩

theorem table_ok (a : Sheet u d) (c : Sheet u e) : (table a c).Correct a c := by
  simp [Table8.Correct,table,Pack.same]

def scan8 (f : G → Bool) :=
  ((((f (false,false,false) && f (false,false,true)) &&
      (f (false,true,false) && f (false,true,true)))) &&
    ((f (true,false,false) && f (true,false,true)) &&
      (f (true,true,false) && f (true,true,true))))

theorem scan8_eq {f : G → Bool} (h : scan8 f = true) : ∀ g, f g = true := by
  simp only [scan8,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩⟩,⟨⟨h₄,h₅⟩,⟨h₆,h₇⟩⟩⟩ := h
  exact eight h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇

def Table8.full (w b p k r n : ℕ) (a : Sheet u d) (c : Sheet u e)
    (t : Table8 d e) (z : G → Ticket (2^(d+e))) (y : Rack) (s : Sorting) :=
  scan8 (fun g => t.safe w b p k r a c g (z g)) &&
    (combine8 w (fun g => t.panel w b p k r a c g (z g))).check w b (spread w n y) s

theorem Table8.credit {a : Sheet u d} {c : Sheet u e} {t : Table8 d e}
    {z : G → Ticket (2^(d+e))} {y : Rack} {s : Sorting}
    (ht : TI ω) (hs : PointGroup.Symmetric ω) (hv : Reads ω k v) (h : t.Correct a c)
    (hz : t.full w b p k r n a c z y s = true) :
    Credit (kernel8 ω r) v w b (height u) n y a.view.frame c.view.frame := by
  rw [full,Bool.and_eq_true] at hz
  unfold Credit Earns
  rw [← Panel.checked _ hz.2 v]
  exact offer ht hs (fun g => price_eq ht hs hv h (scan8_eq hz.1 g))

/-- A concatenation with a table of starting positions. No format
condition is assumed. The packed result itself is checked. -/
def catalog (w offsets data : ℕ) : Rack := fun i =>
  let a := limb 24 offsets i
  let b := limb 24 offsets (i+1)
  ⟨b-a, trim w (b-a) (data >>> (w*a))⟩

end Nematic.Batch
