module

public import Nematic.Copies

/-!
# A stationary four-spin transfer with two independently addressable halves
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

abbrev Leg := Bool ⊕ Bool
abbrev Half := Config Bool
abbrev Column := Config Leg

variable {X D : Type}

abbrev Flow (D : Type) := D → Column → D → D → Column → D → ℝ

def Kraus (K : Flow D) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → D → Column → D → ℝ),
    ∀ a s b c t d, K a s b c t d = ∑ i, v i a s b * v i c t d

variable [Fintype D]

def attach (A : Pairing D X) (K : Flow D) : Pairing D (X ⊕ Leg) :=
  fun b s d t => ∑ a, ∑ c,
    A a (s ∘ Sum.inl) c (t ∘ Sum.inl) * K a (s ∘ Sum.inr) b c (t ∘ Sum.inr) d

theorem attach_pos {A : Pairing D X} {K : Flow D} (hA : Positive A) (hK : Kraus K) :
    Positive (attach A K) := by
  obtain ⟨ι,_,u,hu⟩ := hA
  obtain ⟨κ,_,v,hv⟩ := hK
  refine ⟨ι × κ,inferInstance,fun i b s =>
    ∑ a, u i.1 a (s ∘ Sum.inl) * v i.2 a (s ∘ Sum.inr) b,?_⟩
  intro b s d t
  simp only [attach,hu,hv,Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset D)) (t:=(Finset.univ : Finset ι))]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset D)) (t:=(Finset.univ : Finset κ))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [Fintype X]

def flow (K : Flow D) (v : Word Leg) (b d a c : D) : ℂ :=
  ∑ s, ∑ t, (K a s b c t d:ℂ) * wordOp v s t

def propagate (K : Flow D) (v : Word Leg) (B : D → D → ℂ) (b d : D) : ℂ :=
  ∑ a, ∑ c, B a c * flow K v b d a c

theorem read_attach (A : Pairing D X) (K : Flow D) (w : Word X) (v : Word Leg) :
    read (attach A K) (pairWord w v) = propagate K v (read A w) := by
  funext b d
  simp only [Strip.read,propagate,flow,sum_sides (X:=X) (Y:=Leg),word_factor,attach,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (Config Leg))) (t:=(Finset.univ : Finset D))]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (Config X))) (t:=(Finset.univ : Finset D))]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (Config Leg))) (t:=(Finset.univ : Finset D))]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (Config X))) (t:=(Finset.univ : Finset D))]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (Config Leg))) (t:=(Finset.univ : Finset (Config X)))]
  change (∑ a, ∑ c, ∑ s, ∑ t, ∑ i, ∑ j, (A a s c t:ℂ) * (K a i b c j d:ℂ) *
    (wordOp w s t * wordOp v i j)) = _
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

structure Source (D : Type) [Fintype D] where
  p : D → ℝ
  nonnegative : ∀ a, 0 ≤ p a
  norm : ∑ a, p a = 1
  K : Flow D
  kraus : Kraus K
  trace : ∀ a c, ∑ b, ∑ s, K a s b c s b = if a = c then 1 else 0
  fixed : ∀ b d, ∑ a, p a * ∑ s, K a s b a s d = if b = d then p b else 0

namespace Source
variable (S : Source D)

def start (a b : D) : ℂ := if a = b then S.p a else 0
def startKernel : Pairing D Empty := fun a _ b _ => if a = b then S.p a else 0

theorem start_pos : Positive S.startKernel := by
  refine ⟨D,inferInstance,fun i a _ => if i = a then Real.sqrt (S.p i) else 0,?_⟩
  intro a s b t
  simp [startKernel,ite_mul,mul_ite,← sq,Real.sq_sqrt (S.nonnegative b)]
  split_ifs <;> simp_all

theorem start_read : read S.startKernel [] = S.start := by
  funext a b
  rw [read_empty]
  simp [startKernel,start,Config,apply_ite Complex.ofReal]

theorem start_norm : ∑ a, S.start a a = 1 := by simp [start,← Complex.ofReal_sum,S.norm]

omit [Fintype D] in
theorem empty_flow (K : Flow D) (b d a c : D) :
    flow K [] b d a c = ((∑ s, K a s b c s d:ℝ):ℂ) := by
  simp [flow,Matrix.one_apply]

theorem conserve (B : D → D → ℂ) :
    ∑ b, propagate S.K [] B b b = ∑ a, B a a := by
  unfold propagate
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [empty_flow,← Finset.mul_sum,← Complex.ofReal_sum,S.trace]
  simp [apply_ite Complex.ofReal]

theorem stationary : propagate S.K [] S.start = S.start := by
  funext b d
  simp only [propagate,start,empty_flow,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,← Complex.ofReal_mul,← Complex.ofReal_sum,S.fixed]
  simp [apply_ite Complex.ofReal]

def single (v : Word Leg) : ℂ := ∑ b, propagate S.K v S.start b b
def double (w v : Word Leg) : ℂ := ∑ b, propagate S.K v (propagate S.K w S.start) b b

@[simp] theorem single_nil : S.single [] = 1 := by rw [single,S.stationary,S.start_norm]

theorem double_nil (v : Word Leg) : S.double [] v = S.single v := by
  rw [double,S.stationary,single]

theorem left (A : Pairing D X) (w : Word X) :
    finish (attach A S.K) (relabel Sum.inl w) = finish A w := by
  rw [show relabel (Sum.inl : X → X ⊕ Leg) w = pairWord w [] by simp [pairWord],finish,
    read_attach,S.conserve]
  rfl

theorem last (A : Pairing D X) (ha : read A [] = S.start) (v : Word Leg) :
    read (attach A S.K) (relabel Sum.inr v) = propagate S.K v S.start := by
  rw [show relabel (Sum.inr : Leg → X ⊕ Leg) v = pairWord [] v by rfl,read_attach,ha]

theorem follow (A : Pairing D X) (w : Word X) (u v : Word Leg)
    (hw : read A w = propagate S.K u S.start) :
    finish (attach A S.K) (pairWord w v) = S.double u v := by
  rw [finish,read_attach,hw]
  rfl

end Source
variable {n : ℕ} {S : Source D}

structure Track (S : Source D) (n : ℕ) (A : Pairing D X) (p : ℕ → Leg → X) : Prop where
  pos : Positive A
  legal : ∀ i ≤ n, ∀ j ≤ n, ∀ a b, p i a = p j b → i = j ∧ a = b
  single : ∀ i ≤ n, ∀ v, finish A (relabel (p i) v) = S.single v
  adjacent : ∀ i < n, ∀ w v, finish A (relabel (p i) w ++ relabel (p (i+1)) v) = S.double w v
  edge : ∀ v, read A (relabel (p n) v) = propagate S.K v S.start

namespace Track
variable {A : Pairing D X} {p : ℕ → Leg → X}

def next (p : ℕ → Leg → X) (n i : ℕ) : Leg → X ⊕ Leg :=
  if i ≤ n then Sum.inl ∘ p i else Sum.inr

theorem nil (h : Track S n A p) : read A [] = S.start :=
  (h.edge []).trans S.stationary

theorem normalized (h : Track S n A p) : finish A ∈ ensembles X :=
  h.pos.rep.normal (by rw [finish,h.nil,S.start_norm])

theorem begin (S : Source D) :
    Track S 0 (attach S.startKernel S.K) (fun _ => Sum.inr) := by
  refine ⟨attach_pos S.start_pos S.kraus,?_,?_,by simp, S.last _ S.start_read⟩
  · intro i hi j hj a b he
    exact ⟨by omega,Sum.inr.inj he⟩
  · intro i _ v
    rw [finish,S.last _ S.start_read]
    rfl

theorem more (h : Track S n A p) : Track S (n+1) (attach A S.K) (next p n) := by
  have he (i : ℕ) (hi : i ≤ n) (v : Word Leg) :
      relabel (next p n i) v = relabel Sum.inl (relabel (p i) v) := by
    rw [next,ite_eq_left hi,relabel_comp]
  have hf : next p n (n+1) = Sum.inr := by simp [next]
  refine ⟨attach_pos h.pos S.kraus,?_,?_,?_,by rw [hf]; exact S.last _ h.nil⟩
  · intro i hi j hj a b hv
    unfold next at hv
    split_ifs at hv
    · exact h.legal i ‹_› j ‹_› a b (Sum.inl.inj hv)
    · contradiction
    · contradiction
    · exact ⟨by omega,Sum.inr.inj hv⟩
  · intro i hi v
    rcases Nat.eq_or_lt_of_le hi with rfl|hl
    · rw [hf,finish,S.last _ h.nil]; rfl
    · rw [he i (by omega),S.left,h.single i (by omega)]
  · intro i hi u v
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · rw [he _ le_rfl,hf]
      exact S.follow A _ _ _ (h.edge u)
    · rw [he i (by omega),he (i+1) (by omega),← relabel_append,S.left,h.adjacent i hl]

end Track

theorem Source.strip (S : Source D) (n : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (A : Pairing D X) (p : ℕ → Leg → X), Track S n A p := by
  induction n with
  | zero => exact ⟨_,inferInstance,_,_,Track.begin S⟩
  | succ n ih =>
    obtain ⟨X,_,A,p,h⟩ := ih
    exact ⟨X ⊕ Leg,inferInstance,_,_,h.more⟩

end Nematic.Quilt
