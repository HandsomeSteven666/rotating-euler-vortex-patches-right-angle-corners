import VortexM2.OrchidInputs
import VortexM2.OrchidPowers

open Filter Set
namespace VortexM2.Orchid
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Calyx (Chart bit row image entry rateC arg Align In)
open Frond (Pair)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def offset (q : Tile) (k : ℕ) (u : ℝ) :=
  position k (q.chart.time u-Real.log 96)-arg q.a q.b u

structure Match (q : Tile) (i j k : ℕ) : Prop where
  first : Align q.chart i j
  left : |arg q.a q.b (-1)| ≤ 1
  right : |arg q.a q.b 1| ≤ 1
  start : |offset q k (-1)| ≤ 1/2^100
  finish : |offset q k 1| ≤ 1/2^100

variable {q : Tile} {w e₀ : ℕ}

theorem Match.mem (h : Match q i j k) (hy : y ∈ Icc (-1:ℝ) 1) :
    arg q.a q.b y ∈ Icc (-1:ℝ) 1 := by
  have he := Calyx.mix_bound hy h.left h.right
  rw [show Calyx.mix (arg q.a q.b (-1)) (arg q.a q.b 1) y = arg q.a q.b y by
    unfold Calyx.mix arg;ring] at he
  exact abs_le.mp he

theorem Match.near (h : Match q i j k) (hy : y ∈ Icc (-1:ℝ) 1) (ht : q.chart.time y = L-1) :
    |position k (Grove.span L)-arg q.a q.b y| ≤ 1/2^100 := by
  have he := Calyx.mix_bound hy h.start h.finish
  have hh : Calyx.mix (offset q k (-1)) (offset q k 1) y = offset q k y := by
    unfold Calyx.mix offset position Chart.time arg
    ring
  rw [hh,offset,ht,show L-1-Real.log 96 = Grove.span L by unfold Grove.span Grove.splitAt;ring] at he
  exact he

theorem sample_value (h : Match q i j k) (hs : sample q A e₀ w = true) (hy : y ∈ Icc (-1:ℝ) 1)
    (ht : q.chart.time y = L-1) (hk : Grove.span L ∈ Icc (knot k) (knot (k+1))) :
    |Calyx.value A e₀ (position k (Grove.span L))-image w y| ≤ 1/2^81 := by
  rw [sample,Bool.and_eq_true,decide_eq_true_eq] at hs
  exact Calyx.replace_arg hs.2 hs.1 (Frond.position_mem hk) hy (h.mem hy) (h.near hy ht)

theorem table_value {r : Bank} (h : Match q i j k) (hc : Valid m i j k q r)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (ht : q.chart.time y = place i x-1) :
    |table m i x-image r.tab y| ≤ 1/2^81 := by
  rw [Calyx.table_eq]
  have hl := hc.tab
  rw [tableTest,Bool.and_eq_true,decide_eq_true_eq] at hl
  exact Calyx.replace_arg hl.2 hl.1 hx hy (h.first.mem hy) (h.first.near hy ht)

theorem rotation_value {r : Bank} (h : Match q i j k) (hc : Valid m i j k q r)
    (hy : y ∈ Icc (-1:ℝ) 1) (ht : q.chart.time y = L-1) :
    ‖Pollen.estimate m j (L-1)-rotation r y‖ ≤ 1/2^82 := by
  have hu := Calyx.sound (show Calyx.check q.chart.c q.chart.d
    (Petal.entries (Petal.re m j)) 120 r.re = true from hc.re) hy
  have hv := Calyx.sound (show Calyx.check q.chart.c q.chart.d
    (Petal.entries (Petal.im m j)) 120 r.im = true from hc.im) hy
  rw [← h.first.local_time,ht,Calyx.value] at hu hv
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Pollen.estimate,show (24:ℂ) = (↑(24:ℝ):ℂ) by norm_num]
  simp only [Complex.sub_re,Complex.sub_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
    Complex.conj_re,Complex.conj_im,rotation,Petal.vector,Petal.evaluated,Petal.poly]
  rw [← sub_div,← sub_div,neg_sub_neg,abs_div,abs_div,abs_sub_comm (image r.im y),
    abs_of_pos (by norm_num : (0:ℝ) < 24)]
  linarith only [hu,hv]

end
end VortexM2.Orchid
