module

public import Nematic.Density

/-!
# The swapped two-letter word follows a lattice transposition
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity



open Matrix


theorem follows_swap {X : Type} [Fintype X] {i j : X} (hi : i ≠ j) (a b : C) :
    Follows (wordOp [(i,a,b),(j,b,a)]) (actConfig (Equiv.swap i j)) := by
  intro σ
  simp only [wordOp_cons,wordOp_nil,mul_one,← Matrix.mulVec_mulVec,unitOp_apply,
    Function.update_of_ne (Ne.symm hi)]
  by_cases ha : σ i = a
  · by_cases hb : σ j = b
    · right
      intro ψ
      simp only [ha,hb,ite_true]
      have he := swap_of_bits hi σ
      rw [ha,hb] at he
      exact congrArg ψ he.symm
    · left; simp [hb]
  · left; simp [ha]

theorem route_swap {x y : Cell} (h : x ≠ y) (a b : C) :
    Routed [(x,a,b),(y,b,a)] := by
  intro B m hm
  refine ⟨_,hm.flip lattice_connected x y,?_⟩
  filter_upwards [hm.separate _ _ h] with n hn
  exact follows_swap hn a b

end Nematic.Velocity
