import VortexM2.AucubaBudget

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

def alternate (m j : ℕ) (p : Bool) (z a : Tile) :=
  Compact.tiny 117 (Compact.linkN m j z a) && Compact.tiny (limitM j) (Compact.linkM m j z a) &&
  tiny (tol j) (middle m j p a) && tiny 254 (lower m j p z a)

theorem wide_success {p : Bool} {z a : Tile} (hj : j < 8)
    (hs : sized j z = true) (hc : alternate m j p z a = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    Split (region j) (approx m j x y) (Xval j x) (Yval j x) (theta m y) (turn m p y)
      (z.d.val x y) (diff j (z.d.val x y) (Ginkgo.velocity j z.d x y))
      (z.h.val x y) (Ginkgo.velocity j z.h x y) (a.d.val x y) (a.h.val x y) := by
  simp only [sized,alternate,Bool.and_eq_true] at hs hc
  have hd := Ginkgo.norm (packed_ok j z.d) hs.1.1.1 hx hy
  have hv := Ginkgo.norm (change_ok j z.d) hs.1.1.2 hx hy
  have hj₁ := unscale (j:=j) hv
  have hh := energy_ok (packed_ok j z.h) hs.1.2 hx hy
  have hr := Ginkgo.norm (rate32_ok j z.h) hs.2 hx hy
  have hk := unscale (j:=j) hr
  rw [(sizes j).1] at hd
  rw [(sizes j).2] at hj₁
  rw [Int.cast_ofNat] at hk
  obtain ⟨hu,hl,hm⟩ := limits hj
  have hn := Compact.tiny_bound (Compact.linkN_ok m j z a) hc.1.1.1 (ε:=1/2^74)
    (by norm_num [Compact.slots,Compact.width]) hx hy
  have hm' := Compact.charged (Compact.linkM_ok m j z a) hc.1.1.2
    (le_trans (mul_le_mul_of_nonneg_right (by norm_num [Compact.slots,Compact.width,slots,width]) (by positivity)) hm) hx hy
  have hl' := charged (lower_ok m j p z a) hc.2 hl hx hy
  have hu' := tiny_bound (middle_ok m j p a) hc.1.2 hu hx hy
  exact ⟨hd,hj₁,hh,hk,hn,hm',hu',hl'⟩

end
end VortexM2.Aucuba
