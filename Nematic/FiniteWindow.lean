module

public import Nematic.FiniteGradient
public import Nematic.Bragg

/-!
# Control of translations of square means by their excitation cost
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix


variable {J K : ℝ} {L M : ℕ} {m : Table (Site L)}

def side (M : ℕ) : ℝ := M + 3
theorem side_pos (M : ℕ) : 0 < side M := by unfold side; positivity

def embed (L M : ℕ) (x : Site L) (i : Site M) := x + project L (liftSite M i)

theorem embed_inj (h : M ≤ L) (x : Site L) : Function.Injective (embed L M x) := by
  intro i j e
  have aux (a b : Coord M) (he : (a.val : Coord L) = b.val) : a = b := by
    have ha := a.val_lt
    have hb := b.val_lt
    have hg := congrArg ZMod.val he
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : a.val < L + 3),
      Nat.mod_eq_of_lt (by omega : b.val < L + 3)] at hg
    exact ZMod.val_injective _ hg
  simp only [embed,add_right_inj,project,liftSite,Function.Embedding.coeFn_mk,Int.cast_natCast,
    Prod.mk.injEq] at e
  exact Prod.ext (aux _ _ e.1) (aux _ _ e.2)

theorem embed_self (x i : Site L) : embed L L x i = x + i := by
  simp [embed,project,liftSite]

def avg (M : ℕ) (v : Site L → ℝ) (x : Site L) :=
  block M fun i => v (embed L M x i)

def window (M : ℕ) (x : Site L) : Op (Site L) :=
  ((volume M : ℂ)⁻¹) • ∑ i, unitOp (embed L M x i) (0,0)

theorem window_test (M : ℕ) (x : Site L) :
    window M x = testOp (embed L M x) Finset.univ (signFlip 0) (1/2) (-1/2) := by
  have hv : (Fintype.card (Site M) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [window,testOp,totalOp,signFlip,put_sub,put_one,put_single,one_smul,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,volume,Complex.ofReal_natCast,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_neg,
    smul_sub,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  ext σ τ : 1
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem window_symm (M : ℕ) (x : Site L) : (window M x)ᴴ = window M x := by
  simp [window,conjTranspose_sum,unitOp_adj]

theorem window_left (m : Table (Site L)) (F : Op (Site L)) (M : ℕ) (x : Site L) :
    (moment m (window M x * F)).re = avg M (profile m F) x := by
  simp only [window,smul_mul_assoc,Finset.sum_mul,moment_smul,moment_sum,← Complex.ofReal_inv,
    Complex.re_ofReal_mul,Complex.re_sum,avg,block,profile,smul_eq_mul,Finset.mul_sum]

def costScale (J K : ℝ) := 9 * localCost J K 4 / K

theorem cost_nn' (J : ℝ) (hk : 0 < K) : 0 ≤ costScale J K :=
  div_nonneg (mul_nonneg (by norm_num) (cost_nn ..)) hk.le

theorem window_gradient (hL : Even (L+3)) (hk : 0 < K) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    (hm : Ground J K (torus L).edges m) (h : M ≤ L) (x : Site L) :
    dirichlet (torus L).edges (profile m (window M x)) ≤ costScale J K / side M ^ 2 := by
  have hh := test_cost (simple_torus L) hm hm.1 (mirror_flip 0)
    (sub_self _).le ((embed_inj h x).injOn (s:=↑(Finset.univ : Finset (Site M))))
    (fun _ _ => torus_degree L _) Finset.univ_nonempty (1/2) (-1/2)
  dsimp only at hh
  rw [← form_gap (simple_torus L) (ensemble_family hm.1),← window_test] at hh
  apply (mul_le_mul_iff_right₀ hk).mp
  refine (torus_gradient hL hk ht hu hm _).trans (hh.trans ?_)
  rw [Finset.card_univ,show (Fintype.card (Site M):ℝ)=volume M from rfl,volume_eq]
  unfold costScale side
  norm_num [testCost,crossCost]
  have hc := cost_nn J K 4
  field_simp
  linarith

end Nematic.Loops
