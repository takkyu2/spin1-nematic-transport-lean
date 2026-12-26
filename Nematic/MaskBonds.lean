module

public import Nematic.MaskPrice
public import Nematic.BatchCash
public import Nematic.BatchKey
public import Nematic.WireStar

/-!
# Two-site quadrupoles as integer combinations of diagram keys
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Mask

open Finset Spectral

open Diagram Batch
open Enclosure (upper lower)

def start (x : Cell) := if lower x ≤ 7 then 520 else 65
def finish (x : Cell) := start x + upper x + 64*lower x

def second (sw : Bool) (x : Cell) := finish x + if sw then 1024 else 8192

def bondKey (sw : Bool) (x : Cell) := 2 + 65536*(start x + 8192 + 65536 * second sw x)

variable {ω : State} {v : ℕ → ℝ} {x : Cell} {k : ℕ}

theorem second_bounds (hx : upper x < 15) :
    0 < start x ∧ start x < 1024 ∧ 0 < finish x ∧ finish x < 1024 := by
  unfold finish start
  unfold Enclosure.lower Enclosure.upper at *
  split <;> omega

theorem bond_decode (hx : upper x < 15) (sw : Bool) (hk : 2 ≤ k) :
    decode k (bondKey sw x) =
      if sw then Diagram.swap (start x) (finish x) else Diagram.pair (start x) (finish x) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm]
  obtain ⟨h1,h2,h3,h4⟩ := second_bounds hx
  have h5 : start x + 8192 < 65536 := by omega
  have h6 : second sw x < 65536 := by unfold second; split <;> omega
  simp only [decode,bondKey,letters,(Radix.address (by decide : 2<65536) _).1,
    (Radix.address (by decide : 2<65536) _).2,(Radix.address h5 _).1,(Radix.address h5 _).2,
    Nat.div_eq_of_lt h6,Nat.mod_eq_of_lt h6,letters_zero]
  cases sw <;> simp [Batch.letter,second,Diagram.pair,Diagram.swap] <;> omega

theorem step_sites (hx : upper x < 15) :
    site (finish x) = site (start x) + Enclosure.index x := by
  ext <;> simp [site,finish,start,Enclosure.index] <;> split <;> omega

theorem reduce_coord (x : Cell) : ∃ t a b, PointGroup.move t a b x = Enclosure.index x := by
  refine ⟨decide (x.1.natAbs < x.2.natAbs),decide (x.1 < 0),decide (x.2 < 0),?_⟩
  unfold PointGroup.move Enclosure.index Enclosure.upper Enclosure.lower
  simp only [decide_eq_true_eq]
  split_ifs <;> ext <;> simp only [Prod.fst_swap,Prod.snd_swap] <;> omega

theorem q_sites (ht : TI ω) (hs : PointGroup.Symmetric ω) (hx : upper x < 15) :
    qCorr ω (site (start x)) (site (finish x)) = qCorr ω 0 x := by
  have he (f : Cell → Cell) (h : PointGroup.reflect f ω = ω) (a b : Cell) :
      qCorr ω (f a) (f b) = qCorr ω a b := by
    exact (show _ = qCorr (PointGroup.reflect f ω) a b from rfl).trans (by rw [h])
  have hz (a : Cell) : PointGroup.reflect (a + ·) ω = ω := funext (ht.2 a)
  obtain ⟨t,a,b,hm⟩ := reduce_coord x
  have hu := he _ (hs.act t a b) 0 x
  have hf : PointGroup.move t a b 0 = 0 := by
    cases t <;> cases a <;> cases b <;> simp [PointGroup.move,Prod.swap]
  rw [hf,hm] at hu
  rw [step_sites hx]
  exact (by simpa using he _ (hz (site (start x))) 0 (Enclosure.index x) :
    qCorr ω (site (start x)) (site (start x) + Enclosure.index x) = qCorr ω 0 (Enclosure.index x)).trans hu


theorem read_empty (hv : Reads ω k v) (h : Local ω) : v 0 = 1 := by
  rw [hv _ (by decide)]
  simpa [decode,Diagram.empty] using empty_value h

theorem read_key (hv : Reads ω k v) (hx : upper x < 15) (hk : 2 ≤ k) (sw : Bool) :
    v (bondKey sw x) =
    if sw then transMean ω (site (start x)) (site (finish x))
    else repaintMean ω (site (start x)) (site (finish x)) := by
  have hm : bondKey sw x % 65536 < 32768 := by unfold bondKey; omega
  rw [hv _ hm,bond_decode hx sw hk]
  split
  · exact swap_value ..
  · exact pair_value ..

def quadrupole (x : Cell) (t : ℤ) : Account :=
  if x = 0 then [(0,10*t)]
  else [(bondKey true x,3*t),(bondKey false x,3*t),(0,-2*t)]

theorem quadrupole_eq (ht : TI ω) (hs : PointGroup.Symmetric ω)
    (hv : Reads ω k v) (hk : 2 ≤ k) (hx : upper x < 15) (t : ℤ) :
    cash v (quadrupole x t) = 30 * (t:ℝ) * qCorr ω 0 x := by
  rw [quadrupole]
  split
  next he =>
    rw [he,qCorr_diag ht.1]
    simp [read_empty hv ht.1]
    ring
  next =>
    rw [← q_sites ht hs hx,qCorr_local ht.1]
    simp [read_empty hv ht.1,read_key hv hx hk]
    ring

def terms (p : Wave) : Account := p.flatMap fun u => quadrupole u.1 u.2

theorem terms_eq (ht : TI ω) (hs : PointGroup.Symmetric ω)
    (hv : Reads ω k v) (hk : 2 ≤ k) {p : Wave} (hp : valid p) :
    cash v (terms p) = 30 * eval (qCorr ω 0) p := by
  induction p with
  | nil => simp [terms]
  | cons z p ih =>
    rw [terms,List.flatMap_cons,← terms,cash_append,quadrupole_eq ht hs hv hk (hp z List.mem_cons_self),
      ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)),eval_cons]
    ring

structure Edge where
  unit : ℤ
  trans : ℤ
  sing : ℤ
deriving DecidableEq

def Edge.val (a : Edge) (c d : ℝ) :=
  a.unit + (a.trans:ℝ)*(5*c-3*d+1/3) + (a.sing:ℝ)*(5*c+3*d+1/3)

def Edge.account (a : Edge) : Account :=
  [(0,a.unit),(bondKey true (step false),a.trans),(bondKey false (step false),a.sing)]

theorem Edge.cash_eq (ht : TI ω) (hv : Reads ω k v) (hk : 2 ≤ k) (a : Edge) :
    cash v a.account = a.val (cBond ω false) (dBond ω false) := by
  let x := step false
  have hx : upper x < 15 := by unfold x; decide +kernel
  have he (f : Cell → Cell) (h : PointGroup.reflect f ω = ω) (a b : Cell) :
      transMean ω (f a) (f b) = transMean ω a b ∧
      repaintMean ω (f a) (f b) = repaintMean ω a b := by
    change transMean (PointGroup.reflect f ω) a b = _ ∧ repaintMean (PointGroup.reflect f ω) a b = _
    rw [h]; exact ⟨rfl,rfl⟩
  have hz (a : Cell) : PointGroup.reflect (a + ·) ω = ω := funext (ht.2 a)
  have hh := he _ (hz (site (start x))) 0 x
  rw [add_zero] at hh
  unfold x at hx hh
  rw [account]
  simp only [cash_cons,cash_nil,read_empty hv ht.1,read_key hv hx hk,Bool.false_eq_true,ite_true,ite_false,
    step_sites hx,show Enclosure.index (step false) = step false from rfl,hh.1,hh.2,val,cBond,dBond,dCorr,qCorr_local ht.1]
  ring


end Nematic.Mask
