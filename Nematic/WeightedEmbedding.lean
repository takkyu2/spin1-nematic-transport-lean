module

public import Nematic.WeightedPrice

/-!
# Embedding an arbitrary finite weighted patch into large tori
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


variable {X Y : Type} [Fintype X] [Fintype Y]

theorem inflate (f : X ↪ Y) (ψ : Wave X) :
    ∃ φ : Wave Y, mass φ = mass ψ ∧ pull f (pureMoments φ) = pureMoments ψ := by
  let φ : Wave Y := fun σ => if (splitConfig f σ).1 = 0 then ψ (σ ∘ f) else 0
  have he (u : Config (Exterior f)) : slice f φ u = if u=0 then ψ else 0 := by
    ext σ : 1
    simp [slice,φ,split_glue,ite_apply]
  have hv (A : Op X) : ev φ (extendOp f A) = ev ψ A := by
    rw [extend_ev,Finset.sum_eq_single (0 : Config (Exterior f))]
    · simp [he]
    · intro u _ hu
      simp [he,hu,ev]
    simp
  refine ⟨φ,?_,?_⟩
  · simpa only [extend_one,ev_one,Complex.ofReal_inj] using hv 1
  funext w
  exact (congrArg (ev φ) (extend_word f w).symm).trans (hv _)

theorem mapped_sum (f : X ↪ Y) (g : Y → ℝ) (h : ∀ y, y ∉ Set.range f → g y = 0) :
    ∑ y, g y = ∑ x, g (f x) := by
  rw [← Finset.sum_map (f:=g) Finset.univ f]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => h y (by simpa using hy))).symm

theorem sum_extend (f : X ↪ Y) (w : X → ℝ) :
    ∑ y, (Function.extend f w 0 y)^2 = ∑ x, w x^2 := by
  rw [mapped_sum f _ (fun y hy => by simp [Function.extend_apply' _ _ _ hy])]
  simp only [f.injective.extend_apply]

theorem sum_squares (f : X ↪ Y) (w : X → ℝ) (T : Y → Y) (g : Y → Y → ℝ) :
    let v := Function.extend f w 0
    (∑ x, v x * v (T x) * g x (T x)) =
      ∑ x, ∑ y, if f y = T (f x) then w x*w y * g (f x) (f y) else 0 := by
  intro v
  have ho (y : Y) (hy : y ∉ Set.range f) : v y = 0 := Function.extend_apply' _ _ _ hy
  have he (x : Y) : v x * v (T x) * g x (T x) =
      ∑ y, if y = T x then v x*v y*g x y else 0 := by simp
  rw [mapped_sum f (fun x => v x * v (T x) * g x (T x)) (fun y hy => by simp [ho y hy])]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [he,mapped_sum f _ (fun y hy => by simp [ho y hy])]
  simp only [v,f.injective.extend_apply]

def yieldBound (u : ℝ) (p : X → Cell) (w : X → ℝ) (m : Table X) :=
  ∑ b, ∑ x, ∑ y, if p y = p x + step b then w x * w y * yieldAt u m x y else 0

theorem yield_lift (u : ℝ) (p : X ↪ Cell) (w : X → ℝ) :
    ∀ᶠ L in atTop, ∃ f : X ↪ Site L, ∀ m : Table (Site L),
      let v := Function.extend f w 0
      (∑ b, ∑ x, v x * v (x+project L (step b)) * yieldAt u m x (x+project L (step b))) =
        yieldBound u p w (pull f m) := by
  have ha : ∀ᶠ L in atTop, ∀ (b : Bool) (x y : X),
      project L (p y) = project L (p x + step b) → p y = p x + step b :=
    eventually_all.mpr fun b => eventually_all.mpr fun x => eventually_all.mpr fun y =>
      project_eventually_eq _ _
  filter_upwards [project_eventually_injective p,ha] with L hi he
  let f : X ↪ Site L := ⟨project L ∘ p,hi⟩
  refine ⟨f,fun m => Finset.sum_congr rfl fun b _ => ?_⟩
  rw [sum_squares f w (·+project L (step b))]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hh : f y = f x + project L (step b) ↔ p y = p x + step b := by
    change project L (p y) = project L (p x) + project L (step b) ↔ _
    rw [← project_add]
    exact ⟨he b x y,congrArg _⟩
  rw [hh]
  split_ifs <;> rfl

theorem patch_upper {u : ℝ} (ht : 0 ≤ 1-2*u) (hu : 0 ≤ u) (p : X ↪ Cell) (w : X → ℝ)
    (ψ : Wave X) (hm : mass ψ = 1) :
    yieldBound u p w (pureMoments ψ) ≤ (pressure (-u) 1 - 2) * ∑ x, w x^2 := by
  let L := fun n : ℕ => 2*n+1
  have hl : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ L n by unfold L; omega) tendsto_id
  apply ge_of_tendsto ((((box_pressure_limit (-u) 1).comp hl).sub_const 2).mul_const _)
  filter_upwards [hl.eventually (yield_lift u p w)] with n hn
  obtain ⟨f,hf⟩ := hn
  obtain ⟨φ,hφ,hp⟩ := inflate f ψ
  have hh := weighted_price (L:=L n) ⟨n+2,by unfold L; omega⟩ ht hu φ (hφ.trans hm)
    (Function.extend f w 0)
  rw [hf,hp,sum_extend] at hh
  exact hh

end Nematic.RP
