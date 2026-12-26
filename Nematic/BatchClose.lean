module

public import Nematic.BatchTrace

/-!
# Simultaneous sum rules for diagrams of different lengths
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

variable {n : ℕ} {ω : State}

/-- Move empty positions to the far end without permuting surviving factors. -/
def queue (x : Edge n) : List (Edge n) → List (Edge n)
  | [] => [x]
  | y::w => Edge.pick x.on x y :: queue (Edge.pick x.on y x) w

def compact : List (Edge n) → List (Edge n)
  | [] => []
  | z::w => queue z (compact w)

variable (i : Fin n) (s t : Data n) (w : List (Edge n))

theorem read_queue (x : Edge n) :
    read i (queue x w) = x.part i ++ read i w := by
  induction w generalizing x with
  | nil => rfl
  | cons y w ih =>
    rw [queue,read_cons,ih,Edge.pick_part,Edge.pick_part,read_cons]
    by_cases hx : x.on.atRow i <;> simp [hx,Edge.part]

@[simp] theorem read_compact : read i (compact w) = read i w := by
  induction w with
  | nil => rfl
  | cons z w ih => rw [compact,read_queue,ih,read_cons]

structure Result (n : ℕ) where
  word : List (Edge n)
  ok : Flag n
  loops : List (Flag n)

def stop (s t : Data n) (w : List (Edge n)) (steps : ℕ) : Result n :=
  match steps with
  | 0 => ⟨w,s.same t,[]⟩
  | j+1 =>
    let p := (t.ge s).inv
    let k := s.dec
    let y := remove p k w
    let z := stop (p.pick k s) t y.word j
    ⟨z.word,y.ok.both z.ok,p.both y.free :: z.loops⟩

def factors (i : Fin n) : List (Flag n) → ℕ
  | [] => 1
  | f::l => (if f.atRow i then 3 else 1) * factors i l

theorem stop_eq (h : Local ω) (steps : ℕ) (ok : (stop s t w steps).ok.atRow i) :
    value ω (s.atRow i) (read i w) =
      factors i (stop s t w steps).loops * value ω (t.atRow i) (read i (stop s t w steps).word) := by
  induction steps generalizing w s with
  | zero =>
    simp [stop] at ok
    simp [stop,ok,factors]
  | succ j ih =>
    let p := (t.ge s).inv
    let k := s.dec
    let y := remove p k w
    rw [stop] at ok ⊢
    obtain ⟨hy,hz⟩ := (Flag.at_both ..).mp ok
    have hx := ih (p.pick k s) y.word hz
    have hv : value ω (s.atRow i) (read i w) =
        ((if (p.both y.free).atRow i then 3 else 1 : ℕ):ℝ) *
        value ω ((p.pick k s).atRow i) (read i y.word) := by
      by_cases hp : p.atRow i
      · have ht : t.atRow i < s.atRow i := by simpa [p] using hp
        have hu := peel_spec h (k.atRow i) (read i w) [] rfl _ _ (remove_eq i k w p hp hy)
        have he : k.atRow i + 1 = s.atRow i := by rw [show k = s.dec from rfl,Data.at_dec]; omega
        rw [he] at hu
        simpa [y,hp] using hu
      · have hf := (remove_off i k w p hp).1
        simp [y,hf,hp]
    rw [hv,hx,factors,Nat.cast_mul,mul_assoc]

structure Plan (n : ℕ) where
  keep : Data n
  swaps : List (Data n × Data n)
  steps : ℕ

def clear (s : Data n) (w : List (Edge n)) (p : Plan n) : Result n :=
  let x := reduce s w
  let r := stop x.size p.keep (perm x.size p.swaps x.word) p.steps
  ⟨compact r.word,x.ok.both r.ok,r.loops⟩

theorem clear_eq (h : Local ω) (p : Plan n) (ok : (clear s w p).ok.atRow i) :
    value ω (s.atRow i) (read i w) =
      factors i (clear s w p).loops * value ω (p.keep.atRow i) (read i (clear s w p).word) := by
  unfold clear at ok ⊢
  obtain ⟨hx,hr⟩ := (Flag.at_both ..).mp ok
  obtain ⟨hs,hw,_⟩ := reduce_eq i s w hx
  have hm := stop_eq i _ _ _ h _ hr
  rw [perm_eq,hs,hw] at hm
  rw [read_compact,← hm]
  simpa [moveLegs] using simplify_spec h (s.atRow i) (read i w) []

end Nematic.Batch
