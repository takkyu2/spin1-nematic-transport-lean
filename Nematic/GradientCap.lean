module

public import Nematic.Gradient

/-!
# Taking the cutoff to infinity in the dual Dirichlet estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix


open RP (bump bump_limit bump_zero radius capacity)
variable {D F : Domain} {J : ℝ} {ω : State} {A : Mat}

theorem bump_unit (n : ℕ) (x : Cell) : bump n x ∈ Set.Icc (0:ℝ) 1 := by
  have he (j) : RP.tent (RP.scale n j) (radius x) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast min_le_left _ _) (by positivity)
  constructor
  · unfold bump RP.tent; positivity
  unfold bump
  refine div_le_one_of_le₀ ((Finset.sum_le_sum fun i _ => he i).trans ?_) (by positivity)
  simp

theorem scalar {a b P Q c : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hle : b ≤ a) (hq : Q^2 ≤ c) :
    ((1-a^2)*P-(1-b^2)*Q)^2 ≤ (P-Q)^2+4*c*(a-b)^2 := by
  let X := P-Q
  let Z := 2* |a-b| * |Q|
  have he : |(1-a^2)*P-(1-b^2)*Q| ≤ (1-a^2)* |X|+a*Z := by
    rw [show (1-a^2)*P-(1-b^2)*Q=(1-a^2)*X-(a+b)*(a-b)*Q by unfold X; ring]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 1-a^2 by nlinarith [ha.1,ha.2]),
      abs_mul,abs_mul,abs_of_nonneg (add_nonneg ha.1 hb.1)]
    apply add_le_add_right
    rw [show a*Z = (2*a)* |a-b| * |Q| by unfold Z; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : a+b ≤ 2*a) (abs_nonneg _)) (abs_nonneg _)
  have hz : Z^2 ≤ 4*c*(a-b)^2 := by
    rw [show Z^2 = 4*Q^2*(a-b)^2 by simp [Z,mul_pow];ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans ?_
  have hs : (1-a^2)^2+a^2 ≤ 1 := by
    nlinarith [ha.1,ha.2,mul_nonneg (sq_nonneg a) (show 0 ≤ 1-a^2 by nlinarith [ha.1,ha.2])]
  have hh := mul_le_mul_of_nonneg_right hs (add_nonneg (sq_nonneg |X|) (sq_nonneg Z))
  have hh' : ((1-a^2)* |X|+a*Z)^2 ≤ |X|^2+Z^2 := by
    nlinarith only [hh,sq_nonneg ((1-a^2)*Z-a* |X|)]
  rw [sq_abs] at hh'
  exact hh'.trans (add_le_add_right hz _)

def testField (n : ℕ) (p : Cell → ℝ) (x : Cell) := bump n x ^ 2 * p x

theorem charge_grad {c : ℝ} {p : Cell → ℝ} (hp : ∀ x, p x ^ 2 ≤ c) (n : ℕ) (e : Link) :
    0 ≤ payoff (testField n p) p e + 4*c*(bump n e.1-bump n (tip e))^2 := by
  have h := bump_unit n e.1
  have k := bump_unit n (tip e)
  unfold payoff testField
  rcases le_total (bump n (tip e)) (bump n e.1) with he|he
  · nlinarith only [scalar (P:=p e.1) h k he (hp (tip e))]
  nlinarith only [scalar (P:=p (tip e)) k h he (hp e.1)]

theorem spent (D : Domain) (n : ℕ) :
    (∑ e ∈ links D, (bump n e.1-bump n (tip e))^2) ≤ 98/(n+1:ℝ) := by
  have hh : links D ⊆ out (region D) :=
    fun e he => Finset.mem_product.mpr ⟨(both_mem he).1,Finset.mem_univ _⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => sq_nonneg _)).trans
  rw [out,Finset.sum_product,Finset.sum_comm,Fintype.sum_bool]
  have he (b) : ∑ x ∈ region D, (bump n x-bump n (x+step b))^2 ≤ 49/(n+1:ℝ) := by
    rw [← Finset.sum_attach]
    exact capacity (inPatch (region D)) _ _
  exact (add_le_add (he true) (he false)).trans_eq (by ring)

def Grad (s : Finset Link) (p : Cell → ℝ) :=
  ∑ e ∈ s, (p e.1-p (tip e))^2

theorem gradient (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (ha : Probe A) (s : Finset Link) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ D in (atTop : Filter Domain), ∀ b : BasisOn J ω D, ∀ f : Fin b.n → ℂ,
      Grad s (profile b A f) ≤ power b.E f + ε * mass2 f := by
  have hz : Tendsto (fun n : ℕ => 4*(98/(n+1:ℝ))) atTop (𝓝 0) := by
    rw [show (0:ℝ) = 4*0 by ring]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  obtain ⟨n,h1,h2,h3⟩ := ((hz.eventually (gt_mem_nhds hε)).and
    (((eventually_all_finset s).mpr fun e _ => bump_limit e.1).and
     ((eventually_all_finset s).mpr fun e _ => bump_limit (tip e)))).exists
  let F := cube (RP.R n+1)
  filter_upwards [eventually_ge_atTop (region F),eventually_ge_atTop (s.image Prod.fst)]
    with D hd hs b f
  let p := profile b A f
  let c := mass2 f
  let v := testField n p
  have he : s ⊆ links D :=
    fun e he => touching.mpr (Or.inl (hs (Finset.mem_image_of_mem _ he)))
  have hv (x) (hx : x ∉ F) : v x = 0 := by
    have hh : RP.R n ≤ radius x := by
      unfold F at hx
      rw [in_cube] at hx
      unfold radius
      omega
    simp [v,testField,bump_zero hh]
  let cost (e : Link) := payoff v p e + 4*c*(bump n e.1-bump n (tip e))^2
  have hc : 0 ≤ c := mass_nn f
  have heq : Grad s p = ∑ e ∈ s, cost e :=
    Finset.sum_congr rfl fun e hh => by simp [cost,payoff,v,testField,h2 e hh,h3 e hh]; ring
  apply heq.le.trans
  apply (Finset.sum_le_sum_of_subset_of_nonneg he
    (fun e _ _ => charge_grad (profile_sq hm.1.1 b ha f) n e)).trans
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  apply add_le_add (domination hm ht hu ha b hd v hv f)
  rw [mul_comm ε,mul_comm (4:ℝ) c,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (spent D n) (by norm_num : (0:ℝ) ≤ 4)).trans h1.le) hc

end Nematic.Velocity
