module

public import Nematic.Form

/-!
# A parallel layer of finite trace-preserving channels
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Matrix

variable {X Y I : Type} [Fintype X] [Fintype Y]

structure Channel (Y : Type) [Fintype Y] where
  aux : Type
  [finite : Fintype aux]
  step : aux → Op Y
  unital : ∑ i, act (step i) 1 = 1

attribute [instance] Channel.finite

namespace Channel

variable (G : Channel Y)

def apply (A : Op Y) : Op Y := ∑ i, act (G.step i) A

def push (f : Y ↪ X) (m : Table X) : Table X :=
  ∑ i, post m (extendOp f (G.step i))

def atSite (f : Y ↪ X) (A : Op X) : Op X :=
  ∑ i, act (extendOp f (G.step i)) A

theorem localized (f : Y ↪ X) (A : Op Y) :
    G.atSite f (extendOp f A) = extendOp f (G.apply A) := by
  simp only [atSite,apply,extend_sum,act_extend]

theorem unit (f : Y ↪ X) : G.atSite f 1 = 1 := by
  simpa only [extend_one,apply,G.unital] using G.localized f 1

theorem push_eval (f : Y ↪ X) (m : Table X) (A : Op X) :
    moment (G.push f m) A = moment m (G.atSite f A) := by
  rw [atSite,moment_sum]
  simp_rw [← post_eval]
  simp only [push,moment,Finset.sum_apply,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem normal (f : Y ↪ X) {m : Table X} (h : m ∈ ensembles X) :
    G.push f m ∈ ensembles X := by
  have hr : Rep m := ensemble_family h
  have hp : Rep (G.push f m) := Rep.sum (fun i => hr.post _)
  apply hp.normal
  rw [← hp.word,wordOp_nil,G.push_eval,G.unit,moment_one hr,ensemble_empty h]

theorem right (f : Y ↪ X) (A B : Op X)
    (hb : ∀ U, Commute B (extendOp f U)) :
    G.atSite f (A*B) = G.atSite f A * B := by
  simp only [atSite,act,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by simp only [Matrix.mul_assoc, (hb _).eq]

theorem left (f : Y ↪ X) (A B : Op X)
    (ha : ∀ U, Commute A (extendOp f U)) :
    G.atSite f (A*B) = A * G.atSite f B := by
  simp only [atSite,act,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [← extend_adj,← Matrix.mul_assoc,← (ha _).eq]
    simp only [Matrix.mul_assoc]

theorem fixed (f : Y ↪ X) (A : Op X) (ha : ∀ U, Commute A (extendOp f U)) :
    G.atSite f A = A := by simpa [G.unit] using G.left f A 1 ha


def whenIn (s : Finset I) (i : I) (A : Op Y) := if i ∈ s then G.apply A else A

theorem install (f : I → Y ↪ X)
    (hd : ∀ i j, i ≠ j → ∀ a b, f i a ≠ f j b) {m : Table X}
    (hm : m ∈ ensembles X) (s : Finset I) :
    ∃ n ∈ ensembles X,
      (∀ i A, moment n (extendOp (f i) A) =
        moment m (extendOp (f i) (G.whenIn s i A))) ∧
      ∀ i j, i ≠ j → ∀ A B, moment n (extendOp (f i) A * extendOp (f j) B) =
        moment m (extendOp (f i) (G.whenIn s i A) * extendOp (f j) (G.whenIn s j B)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,hm,by simp [whenIn]⟩
  | @insert k s hk ih =>
    obtain ⟨n,hn,h₁,h₂⟩ := ih
    have hc (i : I) (hi : i ≠ k) (A U : Op Y) :
        Commute (extendOp (f i) A) (extendOp (f k) U) :=
      disjoint_commute _ _ _ _ (hd i k hi)
    refine ⟨_,G.normal (f k) hn,?_,?_⟩
    · intro i A
      rw [G.push_eval]
      by_cases hi : i = k
      · subst i
        rw [G.localized,h₁]
        simp [whenIn,hk]
      · rw [G.fixed _ _ (hc i hi A),h₁]
        simp [whenIn,hi]
    · intro i j hij A B
      rw [G.push_eval]
      by_cases hi : i = k
      · subst i
        rw [G.right _ _ _ (hc j hij.symm B),G.localized,h₂ k j hij]
        simp [whenIn,hk,hij.symm]
      · rw [G.left _ _ _ (hc i hi A)]
        by_cases hj : j = k
        · subst j
          rw [G.localized,h₂ i k hij]
          simp [whenIn,hk,hi]
        · rw [G.fixed _ _ (hc j hj B),h₂ i j hij]
          simp [whenIn,hi,hj]

end Channel
end Nematic.Quilt
