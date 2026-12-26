module

public import Nematic.FiniteWindow

/-!
# Translations of a square test and the variance of the difference
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix


variable {L M N : ℕ} {v : Site L → ℝ} {c : ℝ}

theorem gradient_sum (h : M ≤ L) (v : Site L → ℝ) (x : Site L) (a : Bool) :
    (∑ i, (v (embed L M x i) - v (embed L M (x + project L (step a)) i))^2) ≤
      dirichlet (torus L).edges v := by
  let f (i : Site M) := torusEdge L (embed L M x i,a)
  have hi : Function.Injective f := fun _ _ he => embed_inj h x (congrArg Prod.fst he)
  have hs : Finset.univ.image f ⊆ (torus L).edges := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨(embed L M x i,a),Finset.mem_univ _,rfl⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun e => (v e.1-v e.2)^2)
    hs fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image hi.injOn]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by
    simp only [f,torusEdge,embed,add_right_comm x (project L (step a))])

theorem slide_one (h : M ≤ L) (hg : dirichlet (torus L).edges v ≤ c / side M ^ 2)
    (x : Site L) (a : Bool) :
    dist (avg M v x) (avg M v (x+project L (step a))) ≤ Real.sqrt c / side M ^ 2 := by
  let f (i : Site M) := v (embed L M x i) - v (embed L M (x+project L (step a)) i)
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Site M => (1:ℝ)) f
  simp only [one_pow,one_mul,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,
    show (Fintype.card (Site M):ℝ) = side M ^2 from volume_eq M] at hh
  have hs : 0 < side M := side_pos _
  have he : |∑ i, f i| ≤ Real.sqrt c := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    exact hh.trans ((mul_le_mul_of_nonneg_left ((gradient_sum h v x a).trans hg)
      (sq_nonneg _)).trans_eq (mul_div_cancel₀ _ (by positivity)))
  rw [Real.dist_eq,avg,avg,block_formula,block_formula,← sub_div,← Finset.sum_sub_distrib,
    show volume M = side M^2 from volume_eq _,abs_div,abs_of_pos (by positivity : 0 < side M ^ 2)]
  exact div_le_div_of_nonneg_right he (sq_nonneg _)

theorem slide_steps (h : M ≤ L) (hg : dirichlet (torus L).edges v ≤ c / side M ^ 2)
    (x : Site L) (a : Bool) (n : ℕ) :
    dist (avg M v x) (avg M v (x+n • project L (step a))) ≤
      n * (Real.sqrt c / side M ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul]
    exact (dist_triangle _ _ _).trans (add_le_add ih (slide_one h hg _ a))

theorem slide (h : M ≤ L) (hg : dirichlet (torus L).edges v ≤ c / side M ^ 2)
    (x : Site L) (i : Site N) (hn : side N ≤ 4*side M) :
    dist (avg M v x) (avg M v (embed L N x i)) ≤ 8 * Real.sqrt c / side M := by
  have he : embed L N x i =
      x + i.1.val • project L (step false) + i.2.val • project L (step true) := by
    ext <;> simp [embed,project,step,liftSite,nsmul_eq_mul]
  rw [he]
  refine (dist_triangle _ _ _).trans ((add_le_add (slide_steps h hg x false i.1.val)
    (slide_steps h hg _ true i.2.val)).trans ?_)
  have hx : (i.1.val : ℝ) ≤ side N := by unfold side; exact_mod_cast i.1.val_lt.le
  have hy : (i.2.val : ℝ) ≤ side N := by unfold side; exact_mod_cast i.2.val_lt.le
  have hs := side_pos M
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right (show (i.1.val:ℝ) + i.2.val ≤ 8*side M by linarith)
    (by positivity : 0 ≤ Real.sqrt c / side M ^ 2)).trans_eq ?_
  field_simp


variable {J K : ℝ} {m : Table (Site L)}

theorem variance (hL : Even (L+3)) (hk : 0 < K) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    (hm : Ground J K (torus L).edges m) (h : M ≤ L) (x : Site L)
    (i : Site N) (hn : side N ≤ 4*side M) :
    let D := window M x - window M (embed L N x i)
    form m 1 D D ≤ 16 * Real.sqrt (costScale J K) / side M := by
  have hb (z : Site L) := slide h (window_gradient hL hk ht hu hm h z) x i hn
  let y := embed L N x i
  have he (z : Site L) := hb z
  simp only [Real.dist_eq,← window_left,abs_le] at he
  simp only [form,conjTranspose_sub,window_symm,mul_one,sub_mul,mul_sub,
    moment_sub,Complex.sub_re]
  exact (sub_le_sub (he x).2 (he y).1).trans_eq (by ring)

open scoped ComplexOrder in
theorem word_cs {X : Type} [Fintype X] {g : Table X} (hg : g ∈ ensembles X)
    (w : Word X) (D : Op X) :
    (moment g (wordOp w * D)).re ≤ Real.sqrt (form g 1 D D) := by
  have hr : Rep g := ensemble_family hg
  have hp : (1 : Op X).PosSemidef := Matrix.PosSemidef.one
  have h : form g 1 (wordOp w)ᴴ (wordOp w)ᴴ ≤ 1 := by
    rw [form,conjTranspose_conjTranspose,mul_one,← word_adjW,← wordOp_append,hr.word]
    exact (Complex.re_le_norm _).trans (ensemble_bound hg _)
  have hc := form_cs hr hp (wordOp w)ᴴ D
  rw [show form g 1 (wordOp w)ᴴ D = (moment g (wordOp w * D)).re
    by simp only [form,conjTranspose_conjTranspose,mul_one]] at hc
  exact hc.trans (Real.sqrt_le_sqrt (mul_le_of_le_one_left (form_nn hr hp D) h))

def probe (m : Table (Site L)) (w : Word (Site L)) (x : Site L) :=
  (m (w ++ [(x,0,0)])).re

theorem window_right (hm : Rep m) (w : Word (Site L)) (M : ℕ) (x : Site L) :
    (moment m (wordOp w * window M x)).re = avg M (probe m w) x := by
  have he (z) : moment m (wordOp w * unitOp z (0,0)) = m (w ++ [(z,0,0)]) := by
    rw [← hm.word,wordOp_append,wordOp_cons,wordOp_nil,mul_one]
  simp only [window,mul_smul_comm,Finset.mul_sum,moment_smul,moment_sum,← Complex.ofReal_inv,
    Complex.re_ofReal_mul,Complex.re_sum,avg,block,probe,smul_eq_mul,Finset.mul_sum,he]

def err (J K : ℝ) (M : ℕ) := Real.sqrt (16 * Real.sqrt (costScale J K) / side M)

theorem shift_bound (hL : Even (L+3)) (hk : 0 < K) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    (hm : Ground J K (torus L).edges m) (h : M ≤ L) (x : Site L)
    (i : Site N) (hn : side N ≤ 4*side M) (w : Word (Site L)) :
    dist (avg M (probe m w) x) (avg M (probe m w) (embed L N x i)) ≤ err J K M := by
  rw [Real.dist_eq,abs_le]
  let D := window M x - window M (embed L N x i)
  have hv : Real.sqrt (form m 1 D D) ≤ err J K M :=
    Real.sqrt_le_sqrt (variance hL hk ht hu hm h x i hn)
  have hr : Rep m := ensemble_family hm.1
  have ha := (word_cs hm.1 w D).trans hv
  have hb := word_cs hm.1 w (-D)
  rw [show form m 1 (-D) (-D) = form m 1 D D by simp [form]] at hb
  have hc := hb.trans hv
  rw [show -D = window M (embed L N x i) - window M x from neg_sub _ _] at hc
  simp only [D,mul_sub,moment_sub,Complex.sub_re,
    window_right hr] at ha hc
  exact ⟨by linarith only [hc],ha⟩


end Nematic.Loops
