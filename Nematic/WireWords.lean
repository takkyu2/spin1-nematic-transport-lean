module

public import Nematic.Products
public import Nematic.Remote

/-!
# Elementary contractions of coloured words, with arbitrary spectators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Diagram


variable {V : Type} {ω : Table V}

/-- Interchange two different sites anywhere in a word. -/
theorem switch (h : Local ω) (u v : Word V) {x y : V} (hne : x ≠ y) (i j : Ind) :
    ω (u ++ (x,i)::(y,j)::v) = ω (u ++ (y,j)::(x,i)::v) := by
  let F := insert x (insert y (sites u ∪ sites v))
  obtain ⟨a,ha⟩ := local_word (show sites u ⊆ F by
    exact Finset.Subset.trans Finset.subset_union_left
      ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
  obtain ⟨b,hb⟩ := local_word (show sites v ⊆ F by
    exact Finset.Subset.trans Finset.subset_union_right
      ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
  let s : F := ⟨x,by simp [F]⟩
  let t : F := ⟨y,by simp [F]⟩
  have hd : s ≠ t := fun e => hne (congrArg Subtype.val e)
  let m := fun w => ω (relabel (inPatch F) w)
  have hr : Rep m := ensemble_family (h _ (inPatch F))
  have he : m (a ++ (s,i)::(t,j)::b) = m (a ++ (t,j)::(s,i)::b) := by
    rw [← hr.word,← hr.word, wordOp_append,wordOp_append]
    simp only [wordOp_cons]
    rw [← mul_assoc (unitOp s i), unitOp_commute hd i j,mul_assoc (unitOp t j)]
  simpa only [m,relabel_append,relabel_cons,show inPatch F s = x from rfl,
    show inPatch F t = y from rfl,ha,hb] using he

theorem close (h : Local ω) (u v : Word V) (x : V) (a b c d : C) :
    ω (u ++ (x,a,b)::(x,c,d)::v) =
      if b = c then ω (u ++ (x,a,d)::v) else 0 := by
  let F := insert x (sites u ∪ sites v)
  obtain ⟨s,hs⟩ := local_word (show sites u ⊆ F from
    Finset.subset_union_left.trans (Finset.subset_insert _ _))
  obtain ⟨t,ht⟩ := local_word (show sites v ⊆ F from
    Finset.subset_union_right.trans (Finset.subset_insert _ _))
  let y : F := ⟨x,by simp [F]⟩
  let m := fun w => ω (relabel (inPatch F) w)
  have hr : Rep m := ensemble_family (h _ (inPatch F))
  have he : m (s ++ (y,a,b)::(y,c,d)::t) =
      if b = c then m (s ++ (y,a,d)::t) else 0 := by
    simp only [← hr.word, wordOp_append, wordOp_cons]
    rw [← mul_assoc (unitOp y (a,b)),units_mul]
    split <;> simp [moment]
  simpa only [m,relabel_append,relabel_cons,show inPatch F y = x from rfl,hs,ht] using he

theorem erase (h : Local ω) (u v : Word V) (x : V) :
    ∑ a : C, ω (u ++ (x,a,a)::v) = ω (u ++ v) := by
  let F := insert x (sites u ∪ sites v)
  obtain ⟨s,hs⟩ := local_word (show sites u ⊆ F from
    Finset.subset_union_left.trans (Finset.subset_insert _ _))
  obtain ⟨t,ht⟩ := local_word (show sites v ⊆ F from
    Finset.subset_union_right.trans (Finset.subset_insert _ _))
  let y : F := ⟨x,by simp [F]⟩
  let m := fun w => ω (relabel (inPatch F) w)
  have hr : Rep m := ensemble_family (h _ (inPatch F))
  have he : ∑ a : C, m (s ++ (y,a,a)::t) = m (s ++ t) := by
    simp only [← hr.word,wordOp_append,wordOp_cons,← moment_sum,
      ← Finset.mul_sum,← Finset.sum_mul,units_sum,one_mul]
  simpa only [m,relabel_append,relabel_cons,show inPatch F y = x from rfl,hs,ht] using he

end Nematic.Diagram
