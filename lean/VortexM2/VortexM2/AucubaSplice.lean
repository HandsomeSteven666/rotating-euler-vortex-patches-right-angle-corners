import VortexM2.AucubaParts

open Filter Set
namespace VortexM2.Aucuba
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

open Ginkgo (bits width Tile Split velocity packed_ok rate32_ok
  change_ok unscale sizes)
open Linden (sized energy_ok)
open Tamarix (approx turn theta)
open Laurel (region diff Xval Yval)

set_option exponentiation.threshold 2048

def partitioned (m j : ℕ) (p : Bool) (z a w : Tile) :=
  decide (j = 7) && (
  Compact.tiny 117 (Compact.linkN m j z a) &&
  (Compact.tiny 122 (Compact.lead m j z w) && Compact.tiny 117 (Compact.cross m j z a w)) &&
  tiny (tol j) (middle m j p a) && (tiny 249 (reduced m j p a w) && Compact.tiny 131 (Compact.correct m j z w)))

theorem parts_ok {p : Bool} {z a w : Tile} (hj : j < 8)
    (hs : sized j z = true) (hc : partitioned m j p z a w = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    Split (region j) (approx m j x y) (Xval j x) (Yval j x) (theta m y) (turn m p y)
      (z.d.val x y) (diff j (z.d.val x y) (Ginkgo.velocity j z.d x y))
      (z.h.val x y) (Ginkgo.velocity j z.h x y) (a.d.val x y) (a.h.val x y) := by
  rw [partitioned,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨rfl,hc⟩ := hc
  simp only [sized,Bool.and_eq_true] at hs hc
  have hd := Ginkgo.norm (packed_ok 7 z.d) hs.1.1.1 hx hy
  have hv := Ginkgo.norm (change_ok 7 z.d) hs.1.1.2 hx hy
  have hj₁ := unscale (j:=7) hv
  have hh := energy_ok (packed_ok 7 z.h) hs.1.2 hx hy
  have hr := Ginkgo.norm (rate32_ok 7 z.h) hs.2 hx hy
  have hk := unscale (j:=7) hr
  rw [(sizes 7).1] at hd
  rw [(sizes 7).2] at hj₁
  rw [Int.cast_ofNat] at hk
  obtain ⟨hu,_,_⟩ := limits hj
  have hn := Compact.tiny_bound (Compact.linkN_ok m 7 z a) hc.1.1.1 (ε:=1/2^74)
    (by norm_num [Compact.slots,Compact.width]) hx hy
  have h₁ := Compact.charged (Compact.lead_ok m 7 z w) hc.1.1.2.1 (ε:=1/2^75)
    (by norm_num [Compact.slots,Compact.width,Ginkgo.weight,Laurel.band]) hx hy
  have h₂ := Compact.tiny_bound (Compact.cross_ok m 7 z a w) hc.1.1.2.2 (ε:=1/2^75)
    (by norm_num [Compact.slots,Compact.width]) hx hy
  have h₃ := tiny_bound (reduced_ok m 7 p a w) hc.2.1 (ε:=1/2^63)
    (by norm_num [slots,width,idx]) hx hy
  have h₄ := Compact.charged (Compact.correct_ok m 7 z w) hc.2.2 (ε:=1/2^63)
    (by norm_num [Compact.slots,Compact.width,Ginkgo.weight,Laurel.band]) hx hy
  have hu' := tiny_bound (middle_ok m 7 p a) hc.1.2 hu hx hy
  refine ⟨hd,hj₁,hh,hk,hn,?_,hu',?_⟩
  · unfold Ginkgo.mPart
    rw [(show ∀ a b c : ℂ, a+b-c = (a-w.d.val x y)+(b-(c-w.d.val x y)) by intros;ring)]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))
  unfold Ginkgo.tail
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₃ h₄).trans (by norm_num))

end
end VortexM2.Aucuba
