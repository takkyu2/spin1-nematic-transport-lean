module

public import Nematic.MirrorNull

/-!
# Null-space stability under the internal commutator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder

variable {I : ℕ → Type} [∀ n, Fintype (I n)] {R : Type}
  {G : ∀ n, Generator (I n) R} {A B X Y : Family I}

def changeGram (X A B C : Family I) (n : ℕ) :=
  gram (X n) (C n*A n) (C n*B n) - gram (X n) (A n*C n) (B n*C n)

theorem Null.cross_sum (h : Null X A) (hx : Near G X)
    (ha : Acts G A) (ha' : Acts G (star A)) (hb : Acts G B) :
    Vanishes (fun n => ∑ i ∈ (G n).S, (G n).w i * changeGram X A B (interaction G i) n) := by
  obtain ⟨s,hs⟩ := ha.contact
  obtain ⟨t,ht⟩ := hb.contact
  choose v hv using hx.stable
  have he (i) : Vanishes (fun n => v i * changeGram X A B (interaction G i) n) := by
    by_cases hi : v i = 0
    · simp [hi,Vanishes]
    have hp : 0 < v i := by
      obtain ⟨n,hn,he⟩ := (hv i).exists
      exact lt_of_le_of_ne (he ▸ (hx.good n).weights _ hn) (Ne.symm hi)
    have hc : Crossing G (interaction G i) :=
      ⟨_,hp,(hv i).mono fun n hn => ⟨_,hn.1,hn.2.ge,rfl⟩⟩
    have hl := (h.left hx ha hc (hx.bounded i)).pair hx ((hx.bounded i).mul hb.bound)
    have hr := (h.right hx ha' hc (hx.bounded i)).pair hx (hb.bound.mul (hx.bounded i))
    exact (hl.sub hr).mul _
  refine (Vanishes.finite_sum (s:=s ∪ t)
    (F:=fun i n => v i * changeGram X A B (interaction G i) n) (fun i _ => he i)).congr ?_
  filter_upwards [hs,ht,eventually_all_finset (s ∪ t) |>.mpr (fun i _ => hv i)] with n hn hn' kn
  rw [← Finset.sum_subset (show s ∪ t ⊆ (G n).S from fun i hi => (kn i hi).1)
    (fun i hi h' => by rw [show changeGram X A B (interaction G i) n = 0 from by
      simp only [Finset.mem_union,not_or] at h'
      rw [changeGram,interaction,(hn i hi h'.1).eq,(hn' i hi h'.2).eq,sub_self],mul_zero])]
  exact Finset.sum_congr rfl fun i hi => by rw [(kn i hi).2]

theorem Null.station (h : Null X A) (hx : Near G X)
    (ha : Acts G A) (ha' : Acts G (star A)) (hb : Acts G B) (hb' : Acts G (star B))
    (hd : Bounded (deriv G B)) :
    Vanishes (fun n => gram (X n) (deriv G A n) (B n)) := by
  have h1 := hx.low.pair hx.good (ha'.sand hb' hx.light hx.low.limited)
  have h2 := hx.low.pair hx.good (ha.sand hb hx.light hx.low.limited)
  have h3 := h.pair hx hd
  have h4 := h.cross_sum hx ha ha' hb
  apply (((h1.sub h2).sub h3).sub h4).congr
  filter_upwards with n
  have he := (G n).station (A n) (B n) (X n)
  rw [(hx.good n).pos.sym (sandwich (A n) (X n) (B n))] at he
  change (G n).q (X n) (sandwich (A n)ᴴ (X n) (B n)ᴴ) -
    (G n).q (X n) (sandwich (A n) (X n) (B n)) - _ - _ = _
  rw [he]
  unfold deriv interaction changeGram
  ring

end Nematic.RP
