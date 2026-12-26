module

public import Nematic.Span
public import Nematic.EndpointCBound
public import Nematic.EndpointBBound
public import Nematic.CrossingBound
public import Nematic.RightBandBound

/-!
# Matching the stationary corrections on the full interval
-/

@[expose] public section
noncomputable section

namespace Nematic.Region

open Diagram

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def initial (e : ℝ) := (382009539/500000000) + (-(104265223/1000000000))*e + (126931577/1000000000)*e^2
def initialTilt (c d R : ℝ) := (131554287/1000000000)*c + (27535873/200000000)*d + 4*R/2^90

theorem initial_bound {e c d B I L R : ℝ} (he : 0 ≤ e)
    (hx : 0 ≤ c ∧ c ≤ 1/4 ∧ 0 ≤ d ∧ d ≤ 1/2)
    (ha : 8 * (Spectral.Enclosure.scale:ℝ) * (((0:ℤ):ℝ) - ↑(4:ℤ)*e) * R ≤
      EndpointC.claim.bound EndpointC.correction e c d B I L) (hb : B ≤ goal e) :
    5*c ≤ initial e + e * initialTilt c d R := by
  norm_num only [Mask.Claim.bound,Mask.Claim.line,Mask.Edge.val,Mask.Cost.val,
    Mask.Correction.val,Spectral.Enclosure.scale,EndpointC.claim,EndpointC.correction,
    Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Int.cast_zero] at ha
  unfold goal orderFloor at hb
  unfold initial initialTilt
  linarith only [he,sq_nonneg e,ha,hb,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,
    mul_nonneg he hx.1,mul_nonneg he hx.2.2.1]

def terminal (e : ℝ) := (825338151/1000000000) + (-(81206653/1000000000))*e + (3954411/40000000)*e^2
def terminalTilt (c d R : ℝ) := (15621013/200000000)*c + (81253987/1000000000)*d + 4*R/2^90

theorem terminal_bound {e c d B I L R : ℝ} (he : 0 ≤ e)
    (hx : 0 ≤ c ∧ c ≤ 1/4 ∧ 0 ≤ d ∧ d ≤ 1/2)
    (ha : 8 * (Spectral.Enclosure.scale:ℝ) * (((1:ℤ):ℝ) - ↑(4:ℤ)*e) * R ≤
      EndpointB.claim.bound EndpointB.correction e c d B I L) (hb : B ≤ goal e) :
    5*c + 3*(1/4)*d ≤ terminal e + (e-(1/4)) * terminalTilt c d R := by
  norm_num only [Mask.Claim.bound,Mask.Claim.line,Mask.Edge.val,Mask.Cost.val,
    Mask.Correction.val,Spectral.Enclosure.scale,EndpointB.claim,EndpointB.correction,
    Int.cast_ofNat,Int.cast_neg,Nat.cast_ofNat,Int.cast_zero] at ha
  unfold goal orderFloor at hb
  unfold terminal terminalTilt
  linarith only [he,sq_nonneg e,ha,hb,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,
    mul_nonneg he hx.1,mul_nonneg he hx.2.2.1]

theorem at_origin {c d B I L R : ℝ}
    (hx : 0 ≤ c ∧ c ≤ 1/4 ∧ 0 ≤ d ∧ d ≤ 1/2)
    (hw : trial 0 ≤ 5*c+3*0*d)
    (ha : 8 * (Spectral.Enclosure.scale:ℝ) * (((0:ℤ):ℝ) - ↑(4:ℤ)*0) * R ≤
      EndpointC.claim.bound EndpointC.correction 0 c d B I L) :
    457/1000 ≤ 20*B := by
  norm_num [Mask.Claim.bound,Mask.Claim.line,Mask.Edge.val,Mask.Cost.val,
    Mask.Correction.val,Spectral.Enclosure.scale,EndpointC.claim,EndpointC.correction] at ha
  norm_num [trial] at hw
  linarith only [ha,hw,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]

theorem start_half {J K : ℝ} {ω : State} (hk : 0 < K) (he : J/K = -1/2)
    (h : Bulk J K ω ∨ Minimizes J K ω) : 457/1000 ≤ bragg ω := by
  obtain ⟨_,hm,ht,_⟩ := Response.normalized_ground hk he.ge (by linarith) h
  obtain ⟨ν,hn,hs,hr⟩ := PointGroup.symmetric_minimum hm
  have hw := Quilt.Weave.gain ht hn hs
  have ha := EndpointC.lower hn ht (by linarith) hs
  have zero : 1+2*(J/K) = 0 := by linarith
  rw [zero] at hw ha
  rw [← hr]
  simpa only [mul_div_cancel₀ _ (show (20:ℝ) ≠ 0 by norm_num)] using
    at_origin (box le_rfl (by norm_num) (star_corr hn.1 hs) hw) hw ha

theorem gap0_0 {t : ℝ} (hl : 0 ≤ t) (hh : t ≤ (60049/1000000)) :
    0 < net t (7640213987/10000000000 + t*(1704874897/10000000000)) (initial t) (terminal t) 0
      (26724611/500000000) (28212689/500000000) (4/125) := by
  unfold net initial terminal
  refine quartic hl hh (2320600000000000000/13002387889841524801) (29511259935388649211207/325059697246038120025) (71952855628050756059649812561/325059697246038120025000000) (14057264925352376565565191701952483/81264924311509530006250000000000) (3432362252186849853454488561702483/81264924311509530006250000000000) (1/10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem gap0_1 {t : ℝ} (hl : 0 ≤ t) (hh : t ≤ (60049/1000000)) :
    0 < net t (7640213987/10000000000 + t*(1704874897/10000000000)) (initial t) (terminal t) 0
      (26724611/500000000) (28212689/500000000) (161/1000) := by
  unfold net initial terminal
  refine quartic hl hh (2320600000000000000/13002387889841524801) (18584032672030199211207/325059697246038120025) (42168785781056735128419812561/325059697246038120025000000) (7338256035726799378738175771952483/81264924311509530006250000000000) (1427564008470165399434972631702483/81264924311509530006250000000000) (1/10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem gap1_0 {t : ℝ} (hl : (60049/1000000) ≤ t) (hh : t ≤ (162101/1000000)) :
    0 < net t (7630887447/10000000000 + t*(1860192287/10000000000)) (initial t) (terminal t) 0
      (26724611/500000000) (28212689/500000000) (4/125) := by
  unfold net initial terminal
  refine quartic hl hh (3432433437519494178733914516485693/677900725724196097600000000000000) (1442144827862693604486994006597579/42368795357762256100000000000000) (765114172049921968139072806342897/13558014514483921952000000000000) (2723705614670092053218535527414217/84737590715524512200000000000000) (3175820123148241511852633491244457/677900725724196097600000000000000) (1/10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem gap1_1 {t : ℝ} (hl : (60049/1000000) ≤ t) (hh : t ≤ (162101/1000000)) :
    0 < net t (7630887447/10000000000 + t*(1860192287/10000000000)) (initial t) (terminal t) 0
      (26724611/500000000) (28212689/500000000) (161/1000) := by
  unfold net initial terminal
  refine quartic hl hh (1427635193802809724714398586485693/677900725724196097600000000000000) (802843064703852841470541216597579/42368795357762256100000000000000) (431368392760865532180332836342897/13558014514483921952000000000000) (1371554507982463460454722357414217/84737590715524512200000000000000) (821870267275266813435397921244457/677900725724196097600000000000000) (1/10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem gap2_0 {t : ℝ} (hl : (162101/1000000) ≤ t) (hh : t ≤ (1/4)) :
    0 < net t (7600907576/10000000000 + t*(2045138068/10000000000)) (initial t) (terminal t) 0
      (26724611/500000000) (28212689/500000000) (4/125) := by
  unfold net initial terminal
  refine quartic hl hh (793958941821686154016587360855987/93272960826097044376562500000000) (3757816704342716638723895038355987/93272960826097044376562500000000) (2006344546469947202860998071/37309184330438817750625000) (32930914220961400359123/1492367373217552710025) (3954262500000000000/59694694928702108401) (1/10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem gap2_1 {t : ℝ} (hl : (162101/1000000) ≤ t) (hh : t ≤ (1/4)) :
    0 < net t (7600907576/10000000000 + t*(2045138068/10000000000)) (initial t) (terminal t) 0
      (26724611/500000000) (28212689/500000000) (161/1000) := by
  unfold net initial terminal
  refine quartic hl hh (205471477853442479412278468355987/93272960826097044376562500000000) (1705630869479551922810836145855987/93272960826097044376562500000000) (1077804668067320223837498071/37309184330438817750625000) (19208493019175057859123/1492367373217552710025) (3954262500000000000/59694694928702108401) (1/10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem impossible {e c d R : ℝ} (he : 0 ≤ e) (ht : e ≤ 1/4)
    (hd : 4/125 ≤ d ∧ d ≤ 161/1000)
    (hx : 5*c ≤ initial e + e * initialTilt c d R)
    (hy : 5*c + 3*(1/4)*d ≤ terminal e + (e-1/4)*terminalTilt c d R)
    (h0 : (7640213987/10000000000 + e*(1704874897/10000000000)) ≤ 5*c + 3*e*d)
    (h1 : (7630887447/10000000000 + e*(1860192287/10000000000)) ≤ 5*c + 3*e*d)
    (h2 : (7600907576/10000000000 + e*(2045138068/10000000000)) ≤ 5*c + 3*e*d)
    : False := by
  have hw : initialTilt c d R - terminalTilt c d R ≤
      0 + (26724611/500000000)*c + (28212689/500000000)*d := by
    unfold initialTilt terminalTilt
    exact le_of_eq (by ring)
  rcases le_total e (60049/1000000) with hh0|hl0
  · exact bridge_gap he ht hd (by norm_num : ((26724611/500000000):ℝ) ≤ 1) hx hy hw h0
      (gap0_0 he hh0) (gap0_1 he hh0)
  rcases le_total e (162101/1000000) with hh1|hl1
  · exact bridge_gap he ht hd (by norm_num : ((26724611/500000000):ℝ) ≤ 1) hx hy hw h1
      (gap1_0 hl0 hh1) (gap1_1 hl0 hh1)
  exact bridge_gap he ht hd (by norm_num : ((26724611/500000000):ℝ) ≤ 1) hx hy hw h2
      (gap2_0 hl1 ht) (gap2_1 hl1 ht)

theorem refined : RefinedThrough (-3/8) := by
  intro J K hk hl hu ω h
  obtain ⟨_,hm,he,_⟩ := Response.normalized_ground hk hl (by linarith) h
  obtain ⟨ν,hn,hs,hr⟩ := PointGroup.symmetric_minimum hm
  have ht : 1+2*(J/K) ≤ 1/4 := by linarith
  have hj : 0 ≤ -(J/K) := by linarith
  have ht₀ := star_corr hn.1 hs
  have hw := Quilt.Weave.gain he hn hs
  have hx := box he ht ht₀ hw
  have hd := dipole_box he ht ht₀ hw
  rw [← hr]
  by_contra hsmall
  have hsmall := lt_of_not_ge hsmall
  have hb : bragg ν/20 ≤ goal (1+2*(J/K)) := by
    exact div_le_div_of_nonneg_right hsmall.le (by norm_num)
  have hA := initial_bound he hx (EndpointC.lower hn he hj hs) hb
  have hB := terminal_bound he hx (EndpointB.lower hn he hj hs) hb
  exact impossible he ht hd hA hB
    (Quilt.Weave.gain he hn hs) (Quilt.Crossing.gain he hn hs) (Quilt.RightBand.gain he hn hs)

end Nematic.Region
