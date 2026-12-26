module

public import Nematic.QuiltTrack

/-!
# Three consecutive independent strips including the two outer boundaries
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

variable {D X Y : Type} [Fintype D] [Fintype X] [Fintype Y] {n : ℕ}

/-- Only the central vertical bond samples three distinct rows. -/
def Independent3 (m : Table X) (n : ℕ) (r : Table Y) (f : ℕ → X → Y) : Prop :=
  Independent (Finset.range (n+1)) m r f ∧
  ∀ z, z+2 ≤ n → ∀ u v w, r (relabel (f z) u ++ relabel (f (z+1)) v ++
    relabel (f (z+2)) w) = m u * m v * m w

theorem copies3 (m : Table X) (hm : m ∈ ensembles X) (n : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (r : Table Y) (f : ℕ → X → Y),
      r ∈ ensembles Y ∧ Independent3 m n r f := by
  induction n with
  | zero =>
    refine ⟨X,inferInstance,m,fun _ => id,hm,?_,fun z hz => by omega⟩
    simp [Independent]
  | succ n ih =>
    obtain ⟨Y,_,r,f,hr,hf,h₃⟩ := ih
    obtain ⟨q,hq,hp⟩ := combine hr hm
    let g := fun i => if i = n+1 then (Sum.inr : X → Y ⊕ X) else Sum.inl ∘ f i
    refine ⟨_,inferInstance,q,g,hq,?_,?_⟩
    · rw [Finset.range_add_one]
      convert independent_insert (F:=Finset.range (n+1)) (i:=n+1) (by simp) hm hr hf hq hp using 1
      · ext j; simp
      · funext j; by_cases he : j = n+1 <;> simp [g,he]
    · intro z hz u v w
      have h₁ (i : ℕ) (hi : i ≤ n) (t : Word X) :
          relabel (g i) t = relabel Sum.inl (relabel (f i) t) := by
        rw [show g i = Sum.inl ∘ f i by simp [g,show i ≠ n+1 by omega],relabel_comp]
      rw [h₁ _ (by omega),h₁ _ (by omega),← relabel_append]
      rcases Nat.eq_or_lt_of_le hz with he|hl
      · rw [he,show g (n+1) = Sum.inr by simp [g]]
        exact (hp _ w).trans (by
          rw [hf.2.2 z (by simp; omega) (z+1) (by simp; omega) (by omega)])
      · have hv (t) : q (relabel Sum.inl t) = r t := by
          simpa [pairWord,ensemble_empty hm] using hp t []
        rw [h₁ _ (by omega),← relabel_append,hv,h₃ z (by omega)]

def cells (p : ℕ → ℕ → Leg → X) (r i : ℕ) (u v : Word Leg) : Word X :=
  relabel (p r i) u ++ relabel (p r (i+1)) v

structure Stack (S : Source D) (n : ℕ) (m : Table X) (p : ℕ → ℕ → Leg → X) : Prop where
  valid : m ∈ ensembles X
  legal : ∀ r ≤ n, ∀ s ≤ n, ∀ i ≤ n, ∀ j ≤ n, ∀ a b,
    p r i a = p s j b → r=s ∧ i=j ∧ a=b
  vertical : ∀ r < n, ∀ i ≤ n, ∀ u v,
    m (relabel (p r i) u ++ relabel (p (r+1) i) v) = S.single u * S.single v
  horizontal : ∀ r < n, ∀ i < n, ∀ u v w z,
    m (cells p r i u v ++ cells p (r+1) i w z) = S.double u v * S.double w z
  central : ∀ r, r+2 ≤ n → ∀ i ≤ n, ∀ u v w,
    m (relabel (p r i) u ++ relabel (p (r+1) i) v ++ relabel (p (r+2) i) w) =
      S.single u * S.single v * S.single w

theorem Source.stack (S : Source D) (n : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (m : Table Y) (p : ℕ → ℕ → Leg → Y), Stack S n m p := by
  obtain ⟨X,_,A,g,hg⟩ := S.strip n
  obtain ⟨Y,_,m,f,hm,hf,h₃⟩ := copies3 _ hg.normalized n
  have hm' {i : ℕ} (h : i ≤ n) : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  refine ⟨Y,inferInstance,m,fun r i => f r ∘ g i,hm,?_,?_,?_,?_⟩
  · intro r hr s hs i hi j hj a b he
    obtain ⟨hx,hy⟩ := hf.1 r (hm' hr) s (hm' hs) (g i a) (g j b) he
    exact ⟨hx,hg.legal i hi j hj a b hy⟩
  · intro r hr i hi u v
    rw [← relabel_comp,← relabel_comp,hf.2.2 r (hm' hr.le) (r+1) (hm' hr) (by omega),
      hg.single _ hi,hg.single _ hi]
  · intro r hr i hi u v w z
    simp only [cells,← relabel_comp,← relabel_append,hf.2.2 r (hm' hr.le) (r+1)
      (hm' hr) (by omega),hg.adjacent _ hi]
  · intro r hr i hi u v w
    rw [← relabel_comp,← relabel_comp,← relabel_comp,h₃ r hr,
      hg.single _ hi,hg.single _ hi,hg.single _ hi]

end Nematic.Quilt
