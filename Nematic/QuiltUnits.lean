module

public import Nematic.QuiltSeam

/-!
# Full matrix units split across the two sides of a seam
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

variable {D X : Type} [Fintype D] [Fintype X] {n r i : ℕ}
  {S : Source D} {m l : Table X} {p : ℕ → ℕ → Leg → X} {U : Channel Leg}

abbrev Slot := Half × Half
def bit (z : Slot) := matrixWord z.1 z.2
def unit (x y : Slot) : Word Leg := pairWord (bit x) (bit y)
def entry (A : Op Leg) (x y : Slot) := A (Strip.join x.1 y.1) (Strip.join x.2 y.2)

theorem unit_at (x y : Slot) (a b c d : Half) :
    wordOp (unit x y) (Strip.join a b) (Strip.join c d) =
      if (a,c)=x ∧ (b,d)=y then 1 else 0 := by
  rw [unit,word_factor,bit,bit,unit_entry,unit_entry]
  rcases x with ⟨_,_⟩
  rcases y with ⟨_,_⟩
  simp [ite_and,mul_ite]
  split_ifs <;> simp_all

theorem units_sum (A : Op Leg) :
    A = ∑ x : Slot, ∑ y : Slot, entry A x y • wordOp (unit x y) := by
  ext s t
  obtain ⟨a,b,rfl⟩ := show ∃ a b, Strip.join a b = s from
    ⟨_,_,(sides Bool Bool).symm_apply_apply s⟩
  obtain ⟨c,d,rfl⟩ := show ∃ c d, Strip.join c d = t from
    ⟨_,_,(sides Bool Bool).symm_apply_apply t⟩
  simp [Matrix.sum_apply,unit_at,ite_and,mul_ite,entry]

def upstream (x : Slot) : Word Leg := relabel Sum.inr (bit x)
def downstream (x : Slot) : Word Leg := relabel Sum.inl (bit x)

omit [Fintype X] in
theorem unit_split (p : ℕ → ℕ → Leg → X) (r i : ℕ) (x y : Slot) :
    relabel (seam p r i) (unit x y) =
      relabel (p r i) (upstream x) ++ relabel (p (r+1) i) (downstream y) := by
  simp only [unit,pairWord,upstream,downstream,relabel_append,relabel_comp]
  rfl

theorem expand_one (m : Table X) (hr : Rep m) (f : Leg ↪ X) (A : Op Leg) :
    moment m (extendOp f A) =
      ∑ x : Slot, ∑ y : Slot, entry A x y * m (relabel f (unit x y)) := by
  conv_lhs => rw [units_sum A]
  simp only [extend_sum,extend_smul,extend_word,moment_sum,moment_smul,hr.word]

theorem expand_two (m : Table X) (hr : Rep m) (f g : Leg ↪ X) (A B : Op Leg) :
    moment m (extendOp f A * extendOp g B) =
      ∑ x : Slot, ∑ y : Slot, ∑ z : Slot, ∑ w : Slot,
        entry A x y * entry B z w * m (relabel f (unit x y) ++ relabel g (unit z w)) := by
  conv_lhs => rw [units_sum A,units_sum B]
  simp only [extend_sum,extend_smul,extend_word,Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc]
  simp only [mul_smul_comm,← wordOp_append,moment_sum,moment_smul,hr.word,mul_assoc]

namespace Stack
variable (h : Stack S n m p)
include h

theorem lift1 (hr : r < n) (hi : i ≤ n) (a b : Slot) :
    m (relabel (h.edge hr hi) (unit a b)) =
      S.single (upstream a) * S.single (downstream b) := by
  rw [show (h.edge hr hi : Leg → X) = seam p r i from rfl,unit_split,h.vertical r hr i hi]

theorem lift2 (hr : r+1 < n) (hi : i ≤ n) (a b c d : Slot) :
    m (relabel (h.edge (r:=r) (by omega) hi) (unit a b) ++
      relabel (h.edge hr hi) (unit c d)) =
      S.single (upstream a) * S.single (unit b c) * S.single (downstream d) := by
  change m (relabel (seam p r i) _ ++ relabel (seam p (r+1) i) _) = _
  rw [unit_split,unit_split,← h.central r hr i hi]
  simp only [unit,upstream,downstream,pairWord,relabel_append,List.append_assoc]

theorem lift3 (hr : r < n) (hi : i < n) (a b c d : Slot) :
    m (relabel (h.edge hr hi.le) (unit a b) ++
      relabel (h.edge hr (i:=i+1) hi) (unit c d)) =
      S.double (upstream a) (upstream c) * S.double (downstream b) (downstream d) := by
  have hd : Disjoint (sites (relabel (p (r+1) i) (downstream b)))
      (sites (relabel (p r (i+1)) (upstream c))) := by
    rw [sites_relabel,sites_relabel,Finset.disjoint_left]
    intro x hx hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,_,he⟩ := Finset.mem_image.mp hy
    have := (h.legal r hr.le (r+1) hr (i+1) hi i hi.le k j he).1
    omega
  change m (relabel (seam p r i) _ ++ relabel (seam p r (i+1)) _) = _
  rw [unit_split,unit_split,← h.horizontal r hr i hi,cells,cells,← h.rep.word,← h.rep.word]
  simp only [wordOp_append,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (wordOp (relabel (p (r+1) i) _)),separated_words hd,
    Matrix.mul_assoc]

end Stack
end Nematic.Quilt
