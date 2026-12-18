import VortexM2.OrchidValues
import VortexM2.OrchidMargin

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

open Grove (motion span)
variable {q : Tile} {b₀ : Bank}

theorem head_error (hp : Pollen.Profile m F) (hj : j < 10) (h : Match q i j k)
    (hc : Valid m i j k q b₀) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (ht : q.chart.time y = place i x-1) (hs : place i x-1 ∈ Icc (knot j) (knot (j+1))) :
    |Grove.common m F (entry m) i x-head m b₀ y| ≤ 1/2^61 := by
  have hh := motion_value hp hj h hc hy ht hs
  have hg := Pollen.gain_change (Pollen.unit_motion hp hj hs) hh.2 hh.1
    (Calyx.size_rate hp.order)
  rw [Pollen.gain,Complex.neg_im,neg_sq] at hg
  rw [Grove.common,head,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (table_value h hc hx hy ht) hg).trans (by norm_num))

theorem difference (hp : Pollen.Profile m F) (hj : j < 10) (hk : k < 10) (h : Match q i j k)
    (hc : Valid m i j k q b₀) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (ht : q.chart.time y = place i x-1) (hs : place i x-1 ∈ Icc (knot j) (knot (j+1)))
    (hl : span (place i x) ∈ Icc (knot k) (knot (k+1))) :
    |Grove.joined m F (entry m) i k x-result m b₀ y| ≤ 1/2^47 := by
  have hh := motion_value hp hj h hc hy ht hs
  have hw := (Pollen.width_size hp.order hk hl).1
  rw [← Grove.phase] at hw
  have he := Pollen.sum_change hp.order (Pollen.unit_motion hp hj hs) hh.2 hh.1 hw
    (width_value hp.order hk h hc hy ht hl) (Pollen.zero_size _ _)
    (sine_value hk h hc hy ht hl) (fun n hn => Pollen.vector_size hp.order hk hl hn)
    (fun n hn => mode_value h hc hy ht hl hn)
  dsimp only [Grove.joined,result]
  rw [Pollen.collected_real hp.order,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (head_error hp hj h hc hx hy ht hs) he).trans
    (by norm_num))

def GoalAt (m i k : ℕ) (x : ℝ) : Prop :=
  ∃ j < 10, place i x-1 ∈ Icc (knot j) (knot (j+1)) ∧
    |Pollen.total m i j k (entry m) x| ≤ Pollen.budget (rateC m) (place i x)

theorem conclude (hp : Pollen.Profile m F) (hj : j < 10) (hk : k < 10)
    (h : Match q i j k) (hc : Valid m i j k q b₀) (hx : x ∈ Icc (-1:ℝ) 1)
    (hl : span (place i x) ∈ Icc (knot k) (knot (k+1)))
    (hs : place i x-1 ∈ Icc (knot j) (knot (j+1))) (ht : In q.chart (place i x-1)) :
    GoalAt m i k x := by
  obtain ⟨y,hy,he⟩ := Calyx.hit ht
  have hd := difference hp hj hk h hc hx hy he hs hl
  have hu := Pollen.total_error hp (Calyx.size_rate hp.order) hj hs hk hl
  rw [abs_sub_comm] at hu
  have hb := bound hp.order hc.packed hy
  have hp' : 1 ≤ place i x := by
    have hh := (Sap.knot_mono.monotone (Nat.zero_le j)).trans hs.1
    rw [knot] at hh
    linarith only [hh]
  refine ⟨j,hj,hs,le_trans ?_ (enough hp.order hp')⟩
  have h₁ := abs_sub_le (Pollen.total m i j k (entry m) x)
    (Grove.joined m F (entry m) i k x) (result m b₀ y)
  have h₂ := abs_sub_le (Pollen.total m i j k (entry m) x) (result m b₀ y) 0
  rw [sub_zero,sub_zero] at h₂
  linarith only [hd,hu,hb,h₁,h₂]

end
end VortexM2.Orchid
