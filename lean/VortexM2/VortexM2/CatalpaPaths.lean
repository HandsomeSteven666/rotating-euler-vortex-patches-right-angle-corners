import VortexM2.CatalpaCenter

open Filter Set
namespace VortexM2.Catalpa
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {l r₀ w v : Packet} {ε δ : ℝ}

/-- The log-coordinate paths only require the untruncated upper endpoint. -/
structure Full (d : ℝ) : Prop where
  phase : d ∈ Ioc 0 Real.pi
  upper : 96*d ≤ Real.pi

theorem Full.ceiling_eq (hd : Full d) : ceiling d = 96 := by
  rw [Clover.ceiling,BoundaryLog.top,min_eq_left hd.upper,mul_div_cancel_right₀ _ hd.phase.1.ne']

theorem narrow.full (hd : narrow d) : Full d :=
  ⟨hd.small.phase,by linarith only [hd.small.2,Real.pi_gt_three]⟩

section
open Elm (value edge top bottom low_weight evaluation split_pair)
theorem seam (hp : Profile m F M) (hd : Full d)
    (hx : x ∈ Icc start 96) (he : ∀ p, Ash.cost m 0 F d x p (w 0 p) (v 0 p) ≤ ε) :
    |value m F w d x-value m F v d x-Ash.term m 0 d x w v| ≤ 2*(ε*2^15) := by
  have ht : x ∈ Icc Clover.floor (ceiling d) := by
    rw [hd.ceiling_eq]
    exact Icc_subset_Icc Lime.begins le_rfl hx
  have hh := Ash.jump hp.graph hd.phase ht 0 false (he false)
  have hl := Ash.jump hp.graph hd.phase ht 0 true (he true)
  rw [value,value,Ash.branch,Ash.branch,Ash.term,← Complex.sub_re,← Complex.sub_re,
    add_sub_add_comm,Ash.flux,mul_add,add_sub_add_comm,two_mul]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add hh hl))

theorem bottom_error (hp : Profile m F M) (hd : Full d)
    (he : edge m F w d start (12*start)) :
    |value m F w d start-Elm.bottom m w d| ≤ 2*(11/10^14) := by
  rw [value,Ash.branch,Elm.bottom,Ash.traceAt,Ash.traceAt,
    Ash.end_eq hp.order.1 hd.phase.1 (Clover.floor_pos.trans_le Lime.begins),
    Ash.end_eq hp.order.1 hd.phase.1 (Clover.floor_pos.trans_le Lime.begins)]
  exact split_pair (low_weight hp hd.phase _ _ _ (he false))
    (low_weight hp hd.phase _ _ _ (he true))

theorem top_error (hp : Profile m F M) (hd : Full d)
    (he : edge m F w d 96 (2^36)) :
    |value m F w d 96-Elm.top m F w d| ≤ 2*(2^36/2^89) := by
  have hs : 96*d ≤ Real.pi := hd.upper
  have hh (p : Bool) := (evaluation hp hd.phase hs p ((w 0 p).p 96) ((w 0 p).q 96)).trans
    (div_le_div_of_nonneg_right (he p) (by norm_num))
  rw [value,Ash.branch,Elm.top,Ash.traceAt,Ash.traceAt,
    Ash.end_eq hp.order.1 hd.phase.1 (by norm_num : (0:ℝ)<96),
    Ash.end_eq hp.order.1 hd.phase.1 (by norm_num : (0:ℝ)<96)]
  exact split_pair (hh false) (hh true)

theorem endpoints (hp : Profile m F M) (hd : Full d)
    (h : Track (main m F d) start 96 (value m F w d 96-value m F v d start+s) ε)
    (hl : edge m F v d start (12*start)) (hu : edge m F w d 96 (2^36))
    (he : ε+|Elm.top m F w d-Elm.bottom m v d+s-y| ≤ 32/10^14) :
    Track (main m F d) start 96 y (55/10^14) := by
  apply h.round
  have hh := abs_sub_le (value m F w d 96-value m F v d start+s) (Elm.top m F w d-Elm.bottom m v d+s) y
  rw [add_sub_add_right_eq_sub,sub_sub_sub_comm] at hh
  have hv := abs_sub (value m F w d 96-Elm.top m F w d) (value m F v d start-Elm.bottom m v d)
  linarith only [hh,hv,he,bottom_error hp hd hl,top_error hp hd hu]

end

section
open Oak (Check Chain value packet combine split_join total Piece tolerance nonnegative
  loss weighted pair_bound)
theorem segment (hp : Profile m F M) (hd : Full d)
    (ha : start ≤ a) (hab : a ≤ b) (hb : b ≤ 96)
    (he : 0 ≤ ε) (hf : 0 ≤ δ)
    (hc : ∀ x ∈ Icc a b, ∀ p, Check (w 0 p) m 0 F d x p ε δ) :
    Track (main m F d) a b (Elm.value m F (packet w) d b-Elm.value m F (packet w) d a)
      (loss a b (2*(ε*budget a+δ))) := by
  have hu := nonnegative a
  apply weighted (Clover.floor_pos.trans_le (Lime.begins.trans ha)) hab (by positivity)
  intro x hx
  exact pair_bound hp hd.phase ha (Icc_subset_Icc le_rfl (hb.trans_eq hd.ceiling_eq.symm) hx)
    (hc x hx)

theorem single (hp : Profile m F M) (hd : Full d)
    (ha : start ≤ a) (hab : a ≤ b) (hb : b ≤ 96) (hc : Piece m F d a b w) :
    Chain m F d a b w w 0 (loss a b tolerance) := by
  have hh := segment hp hd ha hab hb (by norm_num : (0:ℝ) ≤ 1/2^59)
    (by norm_num : (0:ℝ) ≤ 1/2^52) hc
  rw [Chain,add_zero]
  apply hh.round
  rw [value,value,sub_self,abs_zero,add_zero,loss,loss]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by unfold tolerance; linarith only [Lime.budget_cap a]) (by norm_num))
    (sub_nonneg.mpr (Real.log_le_log (Clover.floor_pos.trans_le
      (Lime.begins.trans ha)) hab))

theorem join_paths (hp : Profile m F M) (hd : Full d)
    (hl : Chain m F d start (1/2) v l s (loss start (1/2) tolerance+ε))
    (hr : Chain m F d (1/2) 96 r₀ w t (loss (1/2) 96 tolerance+δ))
    (ha : Elm.edge m F (packet v) d start (12*start))
    (hb : Elm.edge m F (packet w) d 96 (2^36))
    (he : ε+δ+|Oak.estimate m F d v l r₀ w s t-y| ≤ 20/10^14) :
    Track (main m F d) start 96 y (55/10^14) := by
  have ht := split_join (by norm_num [start] : start ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 96) hl hr
  apply endpoints hp hd ht ha hb
  change loss start (1/2) tolerance+ε+(loss (1/2) 96 tolerance+δ)+
    |Oak.estimate m F d v l r₀ w s t-y| ≤ _
  linarith only [he,combine start (1/2) 96 tolerance,total]

end

section
open Fir (one correction charge output)
theorem one_bound (hp : Profile m F M) (hd : narrow d)
    (hc : charge m F d l r₀) (p : Bool) :
    ‖Ash.traceAt m 0 F d (1/2) p (Oak.packet l 0 p)-
      Ash.traceAt m 0 F d (1/2) p (Oak.packet r₀ 0 p)-Fir.one m F d l r₀ p‖ ≤ 16/2^62 := by
  rw [Ash.traceAt,Ash.traceAt,Ash.end_eq hp.order.1 hd.1 (by norm_num : (0:ℝ) < 1/2),
    Ash.end_eq hp.order.1 hd.1 (by norm_num : (0:ℝ) < 1/2),Ash.jump_eq]
  exact (estimate hp hd p _ _).trans (div_le_div_of_nonneg_right (hc p) (by norm_num))

theorem correction_bound (hp : Profile m F M) (hd : narrow d)
    (hc : charge m F d l r₀) :
    |Oak.value m F l d (1/2)-Oak.value m F r₀ d (1/2)-correction m F d l r₀| ≤ 1/2^57 := by
  rw [Oak.value,Oak.value,Elm.value,Elm.value,Ash.branch,Ash.branch,← Complex.sub_re,
    add_sub_add_comm,correction]
  exact (Elm.split_pair (one_bound hp hd hc false) (one_bound hp hd hc true)).trans
    (by norm_num)

theorem finish_at (hp : Profile m F M) (hd : narrow d)
    (hl : Oak.Chain m F d start (1/2) v l s (Oak.loss start (1/2) Oak.tolerance+ε))
    (hr : Oak.Chain m F d (1/2) 96 r₀ w t (Oak.loss (1/2) 96 Oak.tolerance+δ))
    (ha : Elm.edge m F (Oak.packet v) d start (12*start))
    (hb : Elm.edge m F (Oak.packet w) d 96 (2^36))
    (hc : charge m F d l r₀)
    (he : ε+δ+|output m F d v l r₀ w s t-y| ≤ 19/10^14) :
    Track (main m F d) start 96 y (55/10^14) := by
  apply join_paths hp hd.full hl hr ha hb
  have hh := abs_sub_le (Oak.estimate m F d v l r₀ w s t) (output m F d v l r₀ w s t) y
  unfold output at he
  rw [Oak.estimate,output,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub] at hh
  rw [Oak.estimate]
  linarith only [he,hh,correction_bound hp hd hc]

end

end
end VortexM2.Catalpa
