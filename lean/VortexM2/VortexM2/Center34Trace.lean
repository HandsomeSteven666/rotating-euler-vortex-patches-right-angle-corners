import VortexM2.Center34
import VortexM2.MfoldEndpoint
import VortexM2.DiagonalOperator

open Set Filter Topology MeasureTheory
namespace VortexM2.Low
open Sector
noncomputable section
variable {m : ℕ} {c : List ℚ} {x : E} {G : ℝ → ℝ}

def Tight (G : ℝ → ℝ) := ∀ s ∈ Ioc 0 Real.pi, G s ≤ 2*s

theorem tight (hc : Small c) (hx : x ∈ region) : Tight (graph c x) :=
  fun s hs => (tube hc hx s hs).2

theorem cap (g : Profile G) (h : Tight G) : Cap G (2*Real.pi) 5 := by
  intro s hs
  exact ⟨(g.pos s hs.1 hs.2).le,by linarith [h s hs,hs.2],by linarith [h s hs,hs.1]⟩

def den (d : ℝ) := d^2*endpointWeight d
def traceF (m : ℕ) (G : ℝ → ℝ) (d : ℝ) := Sector.H m G d (G d) / den d
def diag (m : ℕ) (G : ℝ → ℝ) (d : ℝ) :=
  if d = 0 then 1/(2*Real.pi) else boundary m G d (G d) / (d*endpointWeight d)

theorem den_pos {d : ℝ} (hd : d ∈ Ioc 0 Real.pi) : 0 < den d :=
  endpoint_weight_den_pos ⟨d,hd.1.le,hd.2⟩ hd.1

theorem cont_L : ContinuousOn endpointWeight (Ioc 0 Real.pi) := by
  unfold endpointWeight
  apply continuousOn_const.add
  exact (continuousOn_const.div continuousOn_id (fun _ hd => hd.1.ne')).log
    (fun _ hd => (div_pos Real.pi_pos hd.1).ne')

theorem cont_zero {f : ℝ → ℝ} (hp : ContinuousOn f (Ioc 0 Real.pi))
    (hz : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) : ContinuousOn f (Icc 0 Real.pi) := by
  have he : Icc (0:ℝ) Real.pi = insert 0 (Ioc 0 Real.pi) := by
    ext s
    simp only [mem_Icc,mem_insert_iff,mem_Ioc]
    constructor
    · rintro ⟨a,b⟩
      exact a.eq_or_lt.imp Eq.symm (fun h => ⟨h,b⟩)
    · rintro (rfl|h)
      · exact ⟨le_rfl,Real.pi_pos.le⟩
      · exact ⟨h.1.le,h.2⟩
  rw [he]
  intro d hd
  rw [continuousWithinAt_insert]
  rcases mem_insert_iff.mp hd with rfl|hd
  · exact hz.mono_left (nhdsWithin_mono _ (fun _ h => h.1))
  exact hp d hd

theorem trace_cont (hm : 2 ≤ m) (g : Profile G) (h : Tight G) :
    ContinuousOn (traceF m G) (Icc 0 Real.pi) := by
  have hm1 : 1 ≤ m := by omega
  apply cont_zero
  · have hb := Metric.isBounded_ball.subset (patchM_subset_unit_ball hm1 g.zero g.pos)
    have hs := (mfoldPolarStream_contDiff_one hm1 g.cont hb (speed m G)).continuous
    have hg : Continuous (fun d => mfoldPolarStream m G (speed m G) (d,G d)) :=
      hs.comp (continuous_id.prodMk g.cont)
    have he : ContinuousOn (fun d => H m G d (G d)) (Ioc 0 Real.pi) := by
      apply (continuous_const (y := (m:ℝ)^2) |>.mul hg).continuousOn.congr
      exact fun d hd => (reduction hm1 g.cont g.zero g.pos d (g.pos d hd.1 hd.2).le).symm
    exact he.div ((continuousOn_id.pow 2).mul cont_L) (fun _ hd => (den_pos hd).ne')
  · rw [show traceF m G 0 = 0 by simp [traceF,den]]
    apply endpoint_tendsto_zero_from_bound (ratio g)
    intro d hd hdπ ht
    exact normalize_any_endpoint_bound hd hdπ
      (H_endpoint hm g.cont.measurable (cap g h) hd hdπ (g.pos d hd (by linarith)).le ht)

def res (hm : 2 ≤ m) (hc : Small c) (x : E) (hx : x ∈ region) : E :=
  ⟨⟨fun d => traceF m (graph c x) d, (trace_cont hm (profile hc hx) (tight hc hx)).restrict⟩,
    show traceF m (graph c x) 0 = 0 by simp [traceF,den]⟩

open Classical in
def F (hm : 2 ≤ m) (hc : Small c) (x : E) : E :=
  if h : x ∈ region then res hm hc x h else 0

theorem evalF (hm : 2 ≤ m) (hc : Small c) (hx : x ∈ region) (d : PhaseInterval) :
    (F hm hc x).1 d = traceF m (graph c x) d := by rw [F,dif_pos hx]; rfl

def phaseWeight (m : ℕ) (G : ℝ → ℝ) (s : ℝ) := Real.exp ((1 - 2/(m:ℝ))*G s)
def massU (G v : ℝ → ℝ) :=
  1/(2*Real.pi) * ∫ s, v s * (Real.exp (-G s) * kernelU s (G s)) ∂Sector.μ
def row (m : ℕ) (G v : ℝ → ℝ) (d : ℝ) := source m G v d (G d) / den d

theorem phase_cont (m : ℕ) (g : Profile G) : Continuous (phaseWeight m G) :=
  (continuous_const.mul g.cont).rexp

theorem phase_cancel (m : ℕ) (G : ℝ → ℝ) (s : ℝ) :
    phaseWeight m G s * Real.exp (-G s) = weight m (G s) := by
  rw [phaseWeight,weight,← Real.exp_add]
  congr 1
  ring

theorem phase_bounds (hm : 2 ≤ m) (g : Profile G) (h : Tight G) (s : ℝ) (hs : s ∈ Ioc 0 Real.pi) :
    |phaseWeight m G s| ≤ Real.exp (2*Real.pi) ∧
    |phaseWeight m G s - 1| ≤ (2*Real.exp (2*Real.pi))*s := by
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hb : 2/(m:ℝ) ≤ 1 := (div_le_one (by linarith : 0 < (m:ℝ))).mpr hm2
  have hs0 := g.pos s hs.1 hs.2
  let u := (1-2/(m:ℝ))*G s
  have hu : 0 ≤ u := mul_nonneg (sub_nonneg.mpr hb) hs0.le
  have hu' : u ≤ 2*s := (mul_le_of_le_one_left hs0.le (sub_le_self _ (by positivity))).trans (h s hs)
  have he : Real.exp u ≤ Real.exp (2*Real.pi) := Real.exp_le_exp.mpr (by linarith [hs.2])
  have he' : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu
  change |Real.exp u| ≤ _ ∧ |Real.exp u - 1| ≤ _
  rw [abs_of_pos (Real.exp_pos _),abs_of_nonneg (sub_nonneg.mpr he')]
  have hv := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hv
  exact ⟨he,by nlinarith [mul_le_mul he hu' hu (Real.exp_pos _).le]⟩

theorem ratiolimit {A : ℝ} {f : ℝ → ℝ}
    (hb : ∀ s ∈ Ioc 0 Real.pi, |f s| ≤ A/endpointWeight s) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have hL : Tendsto (fun d => A / endpointWeight d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp endpointWeight_tendsto_atTop).const_mul A
  apply squeeze_zero_norm' _ hL
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds Real.pi_pos).filter_mono
    nhdsWithin_le_nhds] with s hs hp
  rw [Real.norm_eq_abs]
  exact hb s ⟨hs,hp.le⟩

theorem lift_cont {n : ℕ} {f : ℝ → ℝ} {A : ℝ} (hn : 0 < n)
    (hf : Continuous f) (hb : ∀ d ∈ Ioc 0 Real.pi, |f d| ≤ A*d^n) :
    ContinuousOn (fun d => f d / (d^n * endpointWeight d)) (Icc 0 Real.pi) := by
  have hp (d : ℝ) (hd : d ∈ Ioc 0 Real.pi) : 0 < endpointWeight d :=
    zero_lt_one.trans_le (endpointWeight_ge_one ⟨d,hd.1.le,hd.2⟩ hd.1)
  apply cont_zero
  · exact hf.continuousOn.div ((continuousOn_id.pow n).mul cont_L)
      (fun d hd => (mul_pos (pow_pos hd.1 n) (hp d hd)).ne')
  · rw [zero_pow hn.ne',zero_mul,div_zero]
    apply ratiolimit (A := A)
    intro d hd
    have hd0 := pow_pos hd.1 n
    rw [abs_div,abs_of_pos (mul_pos hd0 (hp d hd)),← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hd0).mpr (hb d hd)) (hp d hd).le

#print axioms trace_cont
end
end VortexM2.Low
