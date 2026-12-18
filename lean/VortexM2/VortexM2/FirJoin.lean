import VortexM2.FirCompare

open Filter Set
namespace VortexM2.Fir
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

def charge (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (l r : Packet) :=
  ∀ p, Ash.cost m 0 F d (1/2) (p:=p) (Oak.packet l 0 p) (Oak.packet r 0 p) ≤ 16

def one (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (l r : Packet) (p : Bool) :=
  let a := Oak.packet l 0 p
  let b := Oak.packet r 0 p
  edge m F d p (a.p (1/2)-b.p (1/2)) (a.q (1/2)-b.q (1/2))

def correction (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (l r : Packet) :=
  (one m F d l r false+one m F d l r true).re

theorem one_bound (hp : Profile m F M) (hd : late d)
    (hc : charge m F d l r₀) (p : Bool) :
    ‖Ash.traceAt m 0 F d (1/2) p (Oak.packet l 0 p)-
      Ash.traceAt m 0 F d (1/2) p (Oak.packet r₀ 0 p)-one m F d l r₀ p‖ ≤ 16/2^62 := by
  rw [Ash.traceAt,Ash.traceAt,Ash.end_eq hp.order.1 hd.1 (by norm_num : (0:ℝ) < 1/2),
    Ash.end_eq hp.order.1 hd.1 (by norm_num : (0:ℝ) < 1/2),Ash.jump_eq]
  exact (estimate hp hd p _ _).trans (div_le_div_of_nonneg_right (hc p) (by norm_num))

theorem correction_bound (hp : Profile m F M) (hd : late d)
    (hc : charge m F d l r₀) :
    |Oak.value m F l d (1/2)-Oak.value m F r₀ d (1/2)-correction m F d l r₀| ≤ 1/2^57 := by
  rw [Oak.value,Oak.value,Elm.value,Elm.value,Ash.branch,Ash.branch,← Complex.sub_re,
    add_sub_add_comm,correction]
  exact (Elm.split_pair (one_bound hp hd hc false) (one_bound hp hd hc true)).trans
    (by norm_num)

def output (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (v l r₀ w : Packet) (s t : ℝ) :=
  Elm.top m F (Oak.packet w) d-Elm.bottom m (Oak.packet v) d+
    (s+t+correction m F d l r₀)

theorem finish (hp : Profile m F M) (hd : late d)
    (hl : Oak.Chain m F d start (1/2) v l s (Oak.loss start (1/2) Oak.tolerance+ε))
    (hr : Oak.Chain m F d (1/2) 96 r₀ w t (Oak.loss (1/2) 96 Oak.tolerance+δ))
    (ha : Elm.edge m F (Oak.packet v) d start (12*start))
    (hb : Elm.edge m F (Oak.packet w) d 96 (2^36))
    (hc : charge m F d l r₀)
    (he : ε+δ+|output m F d v l r₀ w s t-y| ≤ 19/10^14) :
    Track (main m F d) start 96 y (55/10^14) := by
  apply Oak.finish hp hd hl hr ha hb
  have hh := abs_sub_le (Oak.estimate m F d v l r₀ w s t) (output m F d v l r₀ w s t) y
  unfold output at he
  rw [Oak.estimate,output,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub] at hh
  rw [Oak.estimate]
  linarith only [he,hh,correction_bound hp hd hc]

end
end VortexM2.Fir
