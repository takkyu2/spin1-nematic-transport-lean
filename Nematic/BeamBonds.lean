module

public import Nematic.BeamChain

/-!
# Exactly one orientation per bond meeting a finite support
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Beam

open Radix Diagram Batch Finset


variable {n : ℕ} (i : Fin n)

/-- A data-dependent indicator includes a backwards edge only if its starting
point is outside the stencil. -/
structure Span (n : ℕ) where
  keep : Flag n
  x : Data n
  y : Data n

def stride (n : ℕ) (a : Bool) := Data.num n (if a then 64 else 1)

def blocks (xs : List (Data n)) (x : Data n) (a : Bool) : List (Span n) :=
  let y := x.sub (stride n a)
  [⟨Flag.yes n,x,x.plus (stride n a)⟩,⟨apart y xs,y,x⟩]

def Sample.ports (u : Sample n) :=
  u.homes.flatMap fun x => blocks u.homes x true ++ blocks u.homes x false

def easy (x : Data n) :=
  ((x.ge (Data.num n 64)).both ((Data.num n 32600).ge x)).both
    (((x.bits 0 6).ge (Data.num n 1)).both ((Data.num n 62).ge (x.bits 0 6)))

theorem increment {x : Data n} (hx : (easy x).atRow i) (a : Bool) :
    pos i (x.plus (stride n a)) = pos i x + step a ∧
    pos i (x.sub (stride n a)) = pos i x - step a := by
  simp only [easy,Flag.at_both,Data.at_ge,Data.at_num,Data.at_bits _ _ (by decide : 0+6 ≤ 15)] at hx
  cases a <;> simp [pos,site,stride,step,Prod.ext_iff] <;> omega

def Span.pay (g : Cell → Cell → ℝ) (z : Span n) :=
  if z.keep.atRow i then g (pos i z.x) (pos i z.y) else 0

def rung (F : Finset Cell) (g : Cell → Cell → ℝ) (x : Cell) (a : Bool) :=
  g x (x+step a) + if x-step a ∉ F then g (x-step a) x else 0

theorem block_eq (xs : List (Data n)) {x : Data n} (hx : (easy x).atRow i)
    (g : Cell → Cell → ℝ) (a : Bool) :
    ((blocks xs x a).map (Span.pay i g)).sum = rung (cells i xs) g (pos i x) a := by
  obtain ⟨hp,hm⟩ := increment i hx a
  simp [blocks,Span.pay,rung,hp,hm]

theorem link_sum (F : Finset Cell) (g : Cell → Cell → ℝ) :
    ∑ x ∈ F, ∑ a, rung F g x a =
      ∑ e ∈ Patch.links F, g e.1 (Patch.tip e) := by
  let f := fun e : Patch.Link => if e.1 ∈ F then g e.1 (Patch.tip e) else 0
  let h := fun e : Patch.Link =>
    if e.1 ∉ F ∧ Patch.tip e ∈ F then g e.1 (Patch.tip e) else 0
  have hs := Patch.start_sum F f (by intro e he; simp [f,he])
  have ht := Patch.end_sum F h (by intro e he; simp [h,he])
  refine Eq.trans (b:=∑ e ∈ Patch.links F, (f e+h e)) ?_ ?_
  · rw [sum_add_distrib,hs,ht,← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => by simp [rung,f,h,Patch.tip,hx]
  refine sum_congr rfl fun e he => ?_
  by_cases hy : e.1 ∈ F
  · simp [f,h,hy]
  have hz : Patch.tip e ∈ F := by
    rcases mem_union.mp he with hu|hu
    · exact (hy (mem_product.mp hu).1).elim
    obtain ⟨⟨x,a⟩,hx,rfl⟩ := mem_image.mp hu
    simpa [Patch.tip,Patch.back] using (mem_product.mp hx).1
  simp [f,h,hy,hz]

theorem cells_sum {xs : List (Data n)} (hn : (xs.map (pos i)).Nodup)
    (b : Data n → List (Span n)) (g : Cell → Cell → ℝ) (f : Cell → ℝ)
    (h : ∀ x ∈ xs, ((b x).map (Span.pay i g)).sum = f (pos i x)) :
    ((xs.flatMap b).map (Span.pay i g)).sum = ∑ x ∈ cells i xs, f x := by
  induction xs with
  | nil => simp [cells]
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at hn
    rw [List.flatMap_cons,List.map_append,List.sum_append,h _ List.mem_cons_self,
      ih hn.2 (fun u hu => h u (List.mem_cons_of_mem _ hu)),cells,cells,List.map_cons,
      List.toFinset_cons,sum_insert (by simpa using hn.1)]

theorem ports_eq (u : Sample n) (h : u.ok.atRow i) (hs : (every easy u.homes).atRow i)
    (g : Cell → Cell → ℝ) :
    (u.ports.map (Span.pay i g)).sum =
    ∑ e ∈ Patch.links (cells i u.homes), g e.1 (Patch.tip e) := by
  rw [← link_sum]
  have hn := nodup i u.homes ((Flag.at_both ..).mp h).1
  apply cells_sum i hn
  intro x hx
  have hy := (at_every ..).mp hs x hx
  rw [List.map_append,List.sum_append,block_eq i _ hy,block_eq i _ hy,Fintype.sum_bool]

end Nematic.Beam
