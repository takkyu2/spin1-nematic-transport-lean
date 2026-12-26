module

public import Nematic.MaskCode

/-!
# Checking full correlations with one multiplication per pair of filters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Mask

open Finset Spectral

def inside (x : Cell) := 0 ≤ x.1 ∧ x.1 < 16 ∧ 0 ≤ x.2 ∧ x.2 < 16
instance (x : Cell) : Decidable (inside x) := by unfold inside; infer_instance

def confined (p : Wave) := ∀ x ∈ p, inside x.1
instance (p : Wave) : Decidable (confined p) := by unfold confined; infer_instance

def direct (x : Cell) := x.1.toNat + 32*x.2.toNat

def forward (w : ℕ) (p : Wave) :=
  (p.map fun x => x.2 * ((2:ℤ)^w)^(direct x.1)).sum

def backward (w : ℕ) (q : Wave) :=
  (q.map fun y => y.2 * ((2:ℤ)^w)^(index (-y.1))).sum

variable {p q : Wave} {a : Fans} {w : ℕ}

theorem cross_narrow (hp : confined p) (hq : confined q) :
    ∀ x ∈ cross p q, narrow x.1 := by
  intro x hx
  obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  specialize hp y hy
  specialize hq z hz
  simp only [inside,narrow,merge,Prod.fst_sub,Prod.snd_sub] at *
  omega

theorem cross_mass (p q : Wave) : absMass (cross p q) = absMass p * absMass q := by
  induction p with
  | nil => simp [cross,absMass]
  | cons x p ih =>
    have he : absMass (q.map (merge x)) = x.2.natAbs * absMass q := by
      clear ih
      induction q with
      | nil => simp [absMass]
      | cons y q ih =>
        simp only [absMass,List.map_cons,List.sum_cons,mul_add] at *
        rw [ih]
        simp [merge,Int.natAbs_mul]
    rw [cross,List.flatMap_cons,← cross]
    simp only [absMass,List.map_append,List.sum_append,List.map_cons,List.sum_cons,add_mul] at *
    rw [ih,he]

theorem place_cross (w : ℕ) (hp : confined p) (hq : confined q) :
    place w (cross p q) = forward w p * backward w q := by
  induction p with
  | nil => simp [cross,place,forward]
  | cons x p ih =>
    have hx := hp x List.mem_cons_self
    have he : place w (q.map (merge x)) = (x.2 * ((2:ℤ)^w)^(direct x.1)) * backward w q := by
      clear ih
      induction q with
      | nil => simp [place,backward]
      | cons y q ih =>
        have hy := hq y List.mem_cons_self
        have ha : index (x.1-y.1) = direct x.1 + index (-y.1) := by
          simp [index,direct,inside] at *
          omega
        specialize ih fun z hz => hq z (List.mem_cons_of_mem _ hz)
        simp only [place,List.map_cons,backward,List.sum_cons,mul_add] at ih ⊢
        rw [ih]
        simp only [merge,ha,pow_add]
        ring
    specialize ih fun z hz => hp z (List.mem_cons_of_mem _ hz)
    rw [cross,List.flatMap_cons,← cross]
    simp only [place,forward,List.map_append,List.sum_append,List.map_cons,List.sum_cons,add_mul] at *
    rw [ih,he]

def weight (f g : Wave × Wave → Wave) (a : Fans) :=
  (a.map fun z => absMass (f z) * absMass (g z)).sum

def product (w : ℕ) (f g : Wave × Wave → Wave) (a : Fans) :=
  (a.map fun z => forward w (f z) * backward w (g z)).sum

def agree (w : ℕ) (f g : Wave × Wave → Wave) (a : Fans) (p : Wave) :=
  decide (0 < w ∧ (∀ z ∈ a, confined (f z) ∧ confined (g z)) ∧
    (∀ x ∈ p, narrow x.1) ∧ weight f g a < 2^(w-1) ∧ absMass p < 2^(w-1) ∧
    product w f g a = place w p)

theorem agree_field {f g : Wave × Wave → Wave} (h : agree w f g a p = true) (C : Cell → Symbol) :
    field C (collect f g a) = field C p := by
  simp only [agree,decide_eq_true_eq] at h
  obtain ⟨hw,hc,hp,hm,hn,he⟩ := h
  refine place_sound hw ?_ hp ?_ hn ?_ C
  · intro x hx
    obtain ⟨z,hz,hx⟩ := List.mem_flatMap.mp hx
    exact cross_narrow (hc z hz).1 (hc z hz).2 x hx
  · rwa [show absMass (collect f g a) = weight f g a by
      clear hm he hc
      induction a with
      | nil => rfl
      | cons z a ih =>
        have hh := cross_mass (f z) (g z)
        simp only [absMass,collect,weight,List.flatMap_cons,List.map_append,List.sum_append,
          List.map_cons,List.sum_cons] at hh ih ⊢
        rw [ih,hh]]
  rw [← he]
  clear he hm
  induction a with
  | nil => rfl
  | cons z a ih =>
    have hh := place_cross w (hc z List.mem_cons_self).1 (hc z List.mem_cons_self).2
    specialize ih fun y hy => hc y (List.mem_cons_of_mem _ hy)
    simp only [place,collect,product,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at hh ih ⊢
    rw [ih,hh]

theorem agree_spec {f g : Wave × Wave → Wave} (h : agree w f g a p = true) :
    field cs (collect f g a) = field cs p :=
  agree_field h cs

def matchesTest (w : ℕ) (a : Fans) (p : Test) :=
  agree w Prod.fst Prod.fst a p.source && agree w Prod.snd Prod.snd a p.probe &&
    agree w Prod.fst Prod.snd a p.overlap

theorem matchesTest_spec {p : Test} (h : matchesTest w a p = true) : Admissible p := by
  simp only [matchesTest,Bool.and_eq_true] at h
  exact (admitted a).change (agree_spec h.1.1) (agree_spec h.1.2) (agree_spec h.2)

end Nematic.Mask
