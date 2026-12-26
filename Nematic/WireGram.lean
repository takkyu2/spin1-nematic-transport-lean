module

public import Nematic.WireCheck

/-!
# Positive Gram kernels with arbitrary shared spin indices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Diagram


open Matrix

variable {ω : State} {ι : Type} [Fintype ι]

theorem words_nn (h : Local ω) (w : ι → Word Cell) (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j * (ω (adjW (w i) ++ w j)).re := by
  let F := Finset.univ.biUnion fun i => sites (w i)
  have ha (i : ι) : sites (w i) ⊆ F :=
    Finset.subset_biUnion_of_mem (fun i => sites (w i)) (Finset.mem_univ i)
  choose u hu using fun i => local_word (ha i)
  let T := fun i => wordOp (u i)
  let m := pull (inPatch F) ω
  have hm : Rep m := h.rep _
  have hp := hm.square (∑ i, (x i : ℂ) • T i)
  have he (i j : ι) : moment m ((T i)ᴴ * T j) = ω (adjW (w i) ++ w j) := by
    rw [show (T i)ᴴ * T j = wordOp (adjW (u i) ++ u j) by rw [wordOp_append,word_adjW],
      hm.word]
    simp [m,relabel_append,relabel_adjW,hu]
  rw [conjTranspose_sum, Finset.sum_mul] at hp
  simpa only [Finset.mul_sum,conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,moment_sum,
    moment_smul,he,Complex.re_sum,Complex.re_ofReal_mul,mul_assoc,mul_left_comm] using hp

/-- The first k labels are shared open indices. Internal colours are summed
independently, including when the two diagrams are equal. -/
def product (k : ℕ) (a b : Drawing) : Drawing :=
  let n := k+a.n+b.n
  let l := moveLegs (fun i => if i < k+a.n then i else n) (dagger a.arrows)
  let r := moveLegs (fun i => if i < k then i else i+a.n) b.arrows
  ⟨n,l ++ r⟩

def kernel (ω : State) (k : ℕ) (a b : Drawing) := expect ω (product k a b)

def entry (k : ℕ) (a : Drawing) (p : Paint) (x : Fin a.n → C) :=
  colours (glue k p (fill x)) a.arrows

theorem kernel_eq (ω : State) (k : ℕ) (a b : Drawing) :
    kernel ω k a b = run k fun p => ∑ x : Fin a.n → C, ∑ y : Fin b.n → C,
      (ω (adjW (entry k a p x) ++ entry k b p y)).re := by
  unfold kernel expect product value
  dsimp only
  rw [run_split,run_split]
  apply run_congr
  intro p
  apply Fintype.sum_congr
  intro x
  apply Fintype.sum_congr
  intro y
  simp only [colours_append,colours_move,dagger_colours,entry]
  let q := glue (k+a.n) (glue k (fill p) (fill x)) (fill y)
  have ha : q ∘ (fun i => if i < k+a.n then i else k+a.n+b.n) = glue k (fill p) (fill x) := by
    funext i
    change q (if _ then _ else _) = _
    by_cases h : i < k+a.n
    · rw [ite_eq_left h]
      exact ite_eq_left h
    rw [ite_eq_right h]
    simp only [q,glue,fill]
    split_ifs <;> first | rfl | omega
  have hb : q ∘ (fun i => if i < k then i else i+a.n) = glue k (fill p) (fill y) := by
    funext i
    simp only [q,Function.comp_apply,glue]
    by_cases h : i < k
    · simp [h,show i < k + a.n by omega]
    simp [h,show ¬i+a.n < k+a.n by omega,show i + a.n - (k + a.n) = i - k by omega]
  rw [ha,hb]

theorem kernel_nn (h : Local ω) (k : ℕ) (a : ι → Drawing) (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j * kernel ω k (a i) (a j) := by
  let I := Σ i, Fin (a i).n → C
  let f (p : Paint) (z : I) := entry k (a z.1) p z.2
  have hp : 0 ≤ run k fun p => ∑ i : I, ∑ j : I, x i.1 * x j.1 *
      (ω (adjW (f p i) ++ f p j)).re :=
    Finset.sum_nonneg fun _ _ => words_nn h _ _
  simp only [kernel_eq,run,Finset.mul_sum]
  simp only [run,I,Fintype.sum_sigma,f] at hp
  refine hp.trans_eq ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2
    ext p
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem kernel_symm (h : Local ω) (k : ℕ) (a b : Drawing) :
    kernel ω k a b = kernel ω k b a := by
  rw [kernel_eq,kernel_eq]
  apply run_congr
  intro p
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro y
  apply Fintype.sum_congr
  intro x
  rw [← Complex.conj_re (ω _),← h.conj,adjW_append,adjW_adjW]

end Nematic.Diagram
