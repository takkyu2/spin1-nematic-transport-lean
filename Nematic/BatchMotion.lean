module

public import Nematic.BatchClose

/-!
# Translations, reflections and adjoints on tables of diagrams
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

variable {n : ℕ}

def combine (p : Flag n) (a b : List (Edge n)) := List.zipWith (Edge.pick p) a b

def reverse (w : List (Edge n)) :=
  w.reverse.map fun z => {z with r := z.c, c := z.r}

def orient (p : Flag n) (w : List (Edge n)) := combine p (reverse w) w

variable (i : Fin n) (p : Flag n) (w : List (Edge n))

theorem read_combine {v : List (Edge n)} (hv : w.length = v.length) :
    read i (combine p w v) = if p.atRow i then read i w else read i v := by
  induction w generalizing v with
  | nil => cases v <;> simp_all [combine]
  | cons z w ih =>
    cases v with
    | nil => simp at hv
    | cons y v =>
      have he := ih (v:=v) (by simpa using hv)
      by_cases h : p.atRow i <;> simp [combine,h] at he ⊢ <;> rw [he]

@[simp] theorem read_reverse : read i (reverse w) = dagger (read i w) := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    have he : reverse (z::w) = reverse w ++ [{z with r:=z.c,c:=z.r}] := by simp [reverse]
    rw [he,read_append,ih,read_cons,read_cons,read_nil]
    by_cases h : z.on.atRow i <;> simp [h,Edge.part,Edge.item,dagger]

@[simp] theorem read_orient :
    read i (orient p w) = if p.atRow i then dagger (read i w) else read i w := by
  rw [orient,read_combine i p _ (by simp [reverse]),read_reverse]

def Data.up (a : Data n) (k : ℕ) : Data n :=
  ⟨(1 <<< k) * extract 16 n a.x 0 (15-k)⟩

theorem Data.at_up (a : Data n) (k : ℕ) (hk : k ≤ 15) :
    (a.up k).atRow i = 2^k * (a.atRow i % 2^(15-k)) := by
  have h (j : ℕ) (hj : j < n) :
      (1 <<< k) * limb 16 (extract 16 n a.x 0 (15-k)) j < 2^15 := by
    rw [Radix.slice hj (by decide) (by omega),Nat.shiftLeft_eq,one_mul]
    apply (Nat.mul_lt_mul_of_pos_left
      (Nat.mod_lt _ (by positivity : 0 < (2:ℕ)^(15-k))) (by positivity : 0 < (2:ℕ)^k)).trans_eq
    rw [← pow_add,Nat.add_sub_of_le hk]
  have ht (j) (hj : j < n) := (h j hj).trans (by decide : (2:ℕ)^15 < 2^16)
  rw [atRow,up,limb_mul ht i.isLt,Nat.mod_eq_of_lt (show _ < 32768 from h i i.isLt),
    Nat.shiftLeft_eq,one_mul,Radix.slice i.isLt (by decide) (by omega),atRow,
    show 32768 = (2:ℕ)^15 by decide,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))]
  simp

structure Action (n : ℕ) where
  turn : Flag n
  hor : Flag n
  ver : Flag n
  dx : Data n
  dy : Data n
  adj : Flag n

def Action.get (i : Fin n) (g : Action n) : Motion :=
  ⟨decide (g.turn.atRow i),decide (g.hor.atRow i),decide (g.ver.atRow i),
    ((g.dx.atRow i:ℤ) - 1024, (g.dy.atRow i:ℤ) - 1024)⟩

def shift (d x : Data n) (s : Flag n) := s.pick (d.sub x) (d.plus x)

def allowed (d x : Data n) :=
  ((Data.num n 4095).ge d).both ((x.ge (Data.num n 1024)).both ((Data.num n 1087).ge x))

theorem shift_eq (d x : Data n) (hx : x.atRow i < 512)
    (h : (allowed d (shift d x p)).atRow i) :
    (shift d x p).atRow i < 1088 ∧ 1024 ≤ (shift d x p).atRow i ∧
    ((shift d x p).atRow i:ℤ) =
      (d.atRow i:ℤ) + (if p.atRow i then -(x.atRow i:ℤ) else (x.atRow i:ℤ)) := by
  simp [allowed,shift] at h
  simp only [shift,Flag.at_pick,Data.at_sub,Data.at_plus]
  split <;> rename_i hp <;> simp [hp] at * <;> omega

def Flag.pickFlag (a b c : Flag n) := (a.both b).either (a.inv.both c)
@[simp] theorem Flag.at_pickFlag (b c : Flag n) :
    (p.pickFlag b c).atRow i ↔ if p.atRow i then b.atRow i else c.atRow i := by
  by_cases hp : p.atRow i <;> simp [pickFlag,hp]

def Action.X (g : Action n) (a : Data n) :=
  shift g.dx (g.turn.pick (a.bits 6 9) (a.bits 0 6)) (g.turn.pickFlag g.ver g.hor)
def Action.Y (g : Action n) (a : Data n) :=
  shift g.dy (g.turn.pick (a.bits 0 6) (a.bits 6 9)) (g.turn.pickFlag g.hor g.ver)
def Action.good (g : Action n) (a : Data n) :=
  (allowed g.dx (g.X a)).both (allowed g.dy (g.Y a))
def Action.xy (g : Action n) (a : Data n) :=
  ((g.X a).bits 0 6).plus (((g.Y a).bits 0 6).up 6)

variable (g : Action n) (a : Data n)

theorem xy_spec (h : (g.good a).atRow i) :
    site ((g.xy a).atRow i) = (g.get i).apply (site (a.atRow i)) := by
  obtain ⟨hx,hy⟩ := (Flag.at_both ..).mp h
  have h₁ : (a.bits 0 6).atRow i = a.atRow i %64 := by
    rw [a.at_bits i (by decide)]; simp
  have h₂ : (a.bits 6 9).atRow i = a.atRow i /64 := by
    have := a.bound i
    rw [a.at_bits i (by decide)]; omega
  have hu : (a.bits 0 6).atRow i < 512 := by rw [h₁]; omega
  have hv : (a.bits 6 9).atRow i < 512 := by rw [h₂]; have := a.bound i; omega
  have ha := shift_eq i _ _ _ (by rw [Flag.at_pick]; split <;> assumption) hx
  have hb := shift_eq i _ _ _ (by rw [Flag.at_pick]; split <;> assumption) hy
  rw [Action.xy,Data.at_plus,Data.at_up i _ _ (by decide),Data.at_bits i _ (by decide),
    Data.at_bits i _ (by decide)]
  unfold Action.X Action.Y
  simp only [site,Motion.apply,PointGroup.move,Action.get,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
  by_cases ht : g.turn.atRow i <;> simp [ht,h₁,h₂] at ha hb ⊢ <;>
    split_ifs at * <;> omega

end Nematic.Batch
