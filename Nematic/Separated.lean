module

public import Nematic.TimeCut

/-!
# Covariance of two separated segments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix

variable {D F G : Domain} {J : ℝ} {ω : State} {A : Mat} {n L k r : ℕ} {T : ℝ}

theorem retained_sum (b : BasisOn J ω D) (A : Mat) (F G : Domain) (T : ℝ) :
    (∑ x ∈ F, ∑ y ∈ G, ∑ i, low b T i * product b A x y i) =
      retained b T (field b A F) (field b A G) := by
  simp only [retained,field,Finset.sum_apply,map_sum,Finset.sum_mul,Finset.mul_sum,
    Complex.re_sum,product]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=G),Finset.sum_comm (s:=F) (t:=G)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def offset (L : ℕ) : Cell := (3*L,0)

theorem gap {x y : Cell} (hx : x ∈ shift (line L) 0) (hy : y ∈ shift (line L) (offset L)) :
    2*L-1+1 < dist x y := by
  simp only [mem_shift,line,rect_mem,offset] at hx hy
  simp [dist] at *
  omega

def pairs (L : ℕ) (g : Cell → Cell → ℝ) :=
  ∑ x ∈ shift (line L) 0, ∑ y ∈ shift (line L) (offset L), g x y

theorem pairs_le (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (ha : Probe A) (hc : Clear ω A) (hk : 4 ≤ k) :
    pairs (32*k) (cov ω A) ≤ 178*(32*k:ℕ) := by
  let L := 32*k
  have hL : 128 ≤ L := by unfold L;omega
  have hk' : 0 < k := by omega
  let F := shift (line L) 0
  let G := shift (line L) (offset L)
  have hf : F.card = L := by simp [F,shift_card,line,rect_card]
  have hg : G.card = L := by simp [G,shift_card,line,rect_card]
  let t := watch L
  let r := 2*L-1
  have ht' : 0 ≤ t := by unfold t watch; positivity
  have hd : ∀ᶠ D in (atTop : Filter Domain), ∀ x ∈ F ∪ G, region (box x r) ⊆ D :=
    (eventually_all_finset _).mpr fun x _ => eventually_ge_atTop _
  obtain ⟨D,h1,h2,h3,h4,h5⟩ := ((strip_bound hm ht hu ha hc hk' 0).and
    ((strip_bound hm ht hu ha hc hk' (offset L)).and
      (hd.and ((eventually_ge_atTop F).and (eventually_ge_atTop G))))).exists
  obtain ⟨s⟩ := sections_exist hm ht hu
  let b := s D
  have hh : retained b t (field b A F) (field b A G) ≤ 177*(L:ℝ) := by
    have hl : tally b t (field b A F) ≤ 177*(L:ℝ) := h1 b
    have hr : tally b t (field b A G) ≤ 177*(L:ℝ) := h2 b
    linarith only [retained_le b t (field b A F) (field b A G),hl,hr]
  have he (x : Cell) (hx : x ∈ F) (y : Cell) (hy : y ∈ G) :
      cov ω A x y ≤ (∑ i, low b t i * product b A x y i) + 4*toll r t*t := by
    rw [cov_value hm.1.1 b ha (h4 hx) (h5 hy)]
    exact filtered ht hu hm.1.1 b ha.adj ha.limit (h3 x (Finset.mem_union_left _ hx))
      (h3 y (Finset.mem_union_right _ hy)) (gap hx hy) ht'
  apply (Finset.sum_le_sum fun x hx => Finset.sum_le_sum (he x hx)).trans
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,retained_sum,hf,hg]
  have herr : (L:ℝ) * (4*toll r t*t) ≤ 1 := toll_le hL
  change _ ≤ 178*(L:ℝ)
  linarith only [hh,mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg (α:=ℝ) L)]

end Nematic.Velocity
