import VortexM2.Center34Op

open Set MeasureTheory Filter Topology
namespace VortexM2.Low
open Sector FiniteCert
noncomputable section
variable {m : ℕ} {c : List ℚ} {x : E} {a Y C : ℝ}

def slopeF (m : ℕ) (G : ℝ → ℝ) (v : E) (d : PhaseInterval) :=
  row m G (sourceDirection v) d -
    (diag m G d + (2/(m:ℝ)) * d * traceF m G d) * v.1 d

def principal (m : ℕ) (c : List ℚ) (v : E) (d : PhaseInterval) :=
  row m (graph c 0) (sourceDirection v) d - diag m (graph c 0) d * v.1 d

def loss (m : ℕ) (Y C : ℝ) :=
  (2/(m:ℝ)) * Real.pi * Y + C * radius34 * (1 - Real.log radius34)

structure Estimates (m : ℕ) (c : List ℚ) (a Y C : ℝ) : Prop where
  lower : ∀ d : PhaseInterval, a ≤ |diag m (graph c 0) d|
  residual : ∀ d : PhaseInterval, |traceF m (graph c 0) d| ≤ Y
  variation : ∀ x ∈ region, ∀ v : E, ∀ d : PhaseInterval,
    |slopeF m (graph c x) v d - principal m c v d| ≤ loss m Y C * ‖v‖

theorem tube_aux (hc : Small c) (hx : x ∈ region) (v : E) {q : ℝ}
    (hq : q ∈ Metric.ball (0:ℝ) (1/(10*(‖v‖+1)))) :
    Cap (fun s => graph c x s + q*sourceDirection v s) (3*Real.pi) 3 := by
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,lt_div_iff₀ (by positivity)] at hq
  have hv : |q| * ‖v‖ ≤ 1/10 := by linarith [abs_nonneg q]
  intro s hs
  have he : |q * sourceDirection v s| ≤ (1/10)*s := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ((direction v).bd s hs) (abs_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hv hs.1.le)
  obtain ⟨h1,h2⟩ := tube hc hx s hs
  obtain ⟨h3,h4⟩ := abs_le.mp he
  dsimp only
  exact ⟨by linarith,by linarith [hs.1,hs.2],by linarith [hs.1]⟩

theorem slope (hm : 2 ≤ m) (hc : Small c) (hx : x ∈ region) (v : E) (d : PhaseInterval) :
    HasDerivAt (fun q : ℝ => traceF m (graph c (x+q • v)) d) (slopeF m (graph c x) v d) 0 := by
  rcases d.2.1.eq_or_lt with he|hd
  · have hz : d = zeroPhase := Subtype.ext he.symm
    have hv : v.1 d = 0 := hz.symm ▸ (show v.1 zeroPhase = 0 from v.2)
    simp only [slopeF,hv,mul_zero,sub_zero,row,traceF,den,← he]
    simpa using (hasDerivAt_const (0:ℝ) (0:ℝ))
  let G := graph c x
  have hG := profile hc hx
  have hdp := hG.pos d hd d.2.2
  have ht (q : ℝ) (hq : q ∈ Metric.ball (0:ℝ) (1/(10*(‖v‖+1)))) :
      0 ≤ G d+q*sourceDirection v d ∧ |G d+q*sourceDirection v d| ≤ 3*Real.pi := by
    have he := tube_aux hc hx v hq d ⟨hd,d.2.2⟩
    exact ⟨he.1,by rw [abs_of_nonneg he.1]; exact he.2.1⟩
  have Hq := (directional (m := m) (by omega) hG.cont.measurable (direction v).meas
    d.2 hdp (norm_nonneg v) (by positivity) ht (direction v).bd
    (fun _ hq => tube_aux hc hx v hq)).div_const (den d)
  have eq (q : ℝ) : graph c (x+q • v) = fun s => G s + q * sourceDirection v s := by
    funext s
    change clampedCandidate c s + s * (x.1 (clampPhase s) + q * v.1 (clampPhase s)) =
      clampedCandidate c s + s*x.1 (clampPhase s) + q * (s*v.1 (clampPhase s))
    ring
  simp_rw [eq]
  convert Hq using 1
  have ev : sourceDirection v d = (d:ℝ)*v.1 d := by
    change (d:ℝ)*v.1 (clampPhase d) = _
    rw [clampPhase_at_interval]
  have hL : 0 < endpointWeight d := zero_lt_one.trans_le (endpointWeight_ge_one d hd)
  simp only [slopeF,row,diag,if_neg hd.ne',traceF,den,G,ev]
  field_simp
  ring

theorem segment {z : E} (hx : x ∈ region) (hz : z ∈ region) {t : ℝ} (ht : t ∈ Icc 0 1) :
    x + t • (z-x) ∈ region := by
  have h := (convex_closedBall (0:E) radius34) hx hz
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
  convert h using 1
  module

theorem line (hm : 2 ≤ m) (hc : Small c) {z : E} (hx : x ∈ region) (hz : z ∈ region)
    (d : PhaseInterval) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (fun q : ℝ => (F hm hc (x+q • (z-x))).1 d)
      (slopeF m (graph c (x+t • (z-x))) (z-x) d) (Icc 0 1) t := by
  let p := x+t • (z-x)
  let v := z-x
  have hq : HasDerivAt (fun q : ℝ => traceF m (graph c (p+q • v)) d)
      (slopeF m (graph c p) v d) ((fun q => q-t) t) := by
    simp only [sub_self]
    exact slope hm hc (segment hx hz ht) v d
  have hi := hq.comp (h := fun q : ℝ => q-t) t ((hasDerivAt_id' t).sub_const t)
  rw [mul_one] at hi
  have he (q : ℝ) (hu : q ∈ Icc 0 1) : (F hm hc (x+q • (z-x))).1 d =
      ((fun a => traceF m (graph c (p+a • v)) d) ∘ (fun a => a-t)) q := by
    rw [evalF hm hc (segment hx hz hu),Function.comp_apply,
      show p+(q-t) • v = x+q • (z-x) by unfold p v; module]
  exact hi.hasDerivWithinAt.congr he (he t ht)

theorem transversal (hm : 2 ≤ m) (hc : Small c) (e : Estimates m c a Y C)
    (hl : loss m Y C < a) (hx : x ∈ region)
    (hz : ∀ d ∈ Ioc 0 Real.pi, H m (graph c x) d (graph c x d) = 0)
    (s : ℝ) (hs : s ∈ Ioc 0 Real.pi) : deriv (H m (graph c x) s) (graph c x s) ≠ 0 := by
  let d : PhaseInterval := ⟨s,hs.1.le,hs.2⟩
  have hd : d ≠ zeroPhase := fun h => hs.1.ne' (congrArg Subtype.val h)
  let G := graph c x
  have g := profile hc hx
  have hder := height_deriv (m := m) (by omega) d.2 (g.pos s hs.1 hs.2)
    g.cont.measurable (cap g (tight hc hx))
  rw [hder.deriv,hz s hs,mul_zero,sub_zero,neg_ne_zero]
  intro hb
  have hD : diag m G s = 0 := by rw [diag,if_neg hs.1.ne',hb,zero_div]
  have hR : traceF m G s = 0 := by rw [traceF,hz s hs,zero_div]
  let v := phaseBumpSeq d hd
  have he (n : ℕ) : |row m G (sourceDirection (v n)) s -
      (row m (graph c 0) (sourceDirection (v n)) s - diag m (graph c 0) s)| ≤ loss m Y C := by
    have h := e.variation x hx (v n) d
    have hv : (v n).1 d = 1 := phaseBump_at ..
    have hv' : ‖v n‖ = 1 := phaseBumpSeq_norm ..
    change |(row m G _ s - (diag m G s + _ * traceF m G s) * (v n).1 d) -
      (row m (graph c 0) _ s - diag m (graph c 0) s * (v n).1 d)| ≤ _ at h
    rw [hD,hR,hv,hv',mul_zero,add_zero,zero_mul,sub_zero,mul_one,mul_one] at h
    exact h
  have ht := (vanishing hm g (tight hc hx) d hs.1 hd).sub
    ((vanishing hm (profile hc mem) (tight hc mem) d hs.1 hd).sub_const (diag m (graph c 0) s))
  have huu := le_of_tendsto ht.abs (Eventually.of_forall he)
  rw [zero_sub,zero_sub,neg_neg] at huu
  exact (not_le.mpr hl) ((e.lower d).trans huu)

#print axioms slope
#print axioms transversal
end
end VortexM2.Low
