import VortexM2.LigustrumTiny
import VortexM2.LigustrumTiles

open Filter Set
namespace VortexM2.Ligustrum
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

open Ginkgo (Tile Split velocity
  change_ok unscale sizes)
open Linden (sized energy_ok)
open Myrica (approx turn theta)
open Laurel (region diff Xval Yval)

set_option exponentiation.threshold 2048

theorem limits (hj : j < 7) :
    (3/2)*(slots (idx j):ℝ)*2^(tol j) ≤ 2^329*(Laurel.region j).tol ∧
    (3/2)*(slots (idx j):ℝ)*2^254 ≤ 2^329*((Ginkgo.weight j:ℝ)*(1/2^62)) ∧
    (3/2)*(slots j:ℝ)*2^(limitM j) ≤ 2^208*((Ginkgo.weight j:ℝ)*(1/2^74)) := by
  interval_cases j <;> norm_num [slots,width,height,idx,tol,limitM,Ginkgo.weight,Laurel.region,
    Laurel.Region.tol,Laurel.band,Flax.band,Flax.band0,Flax.band1,Flax.band2,Flax.band3]

theorem split_success {p : Bool} {z a : Tile} (hj : j < 7)
    (hs : sized j z = true) (hc : fast m j p z a = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    Split (region j) (approx m j x y) (Xval j x) (Yval j x) (theta m y) (turn m p y)
      (z.d.val x y) (diff j (z.d.val x y) (Ginkgo.velocity j z.d x y))
      (z.h.val x y) (Ginkgo.velocity j z.h x y) (a.d.val x y) (a.h.val x y) := by
  simp only [sized,fast,Bool.and_eq_true] at hs hc
  have hd := Ginkgo.norm (Ginkgo.packed_ok j z.d) hs.1.1.1 hx hy
  have hv := Ginkgo.norm (change_ok j z.d) hs.1.1.2 hx hy
  have hj₁ := unscale (j:=j) hv
  have hh := energy_ok (Ginkgo.packed_ok j z.h) hs.1.2 hx hy
  have hr := Ginkgo.norm (Ginkgo.rate32_ok j z.h) hs.2 hx hy
  have hk := unscale (j:=j) hr
  rw [(sizes j).1] at hd
  rw [(sizes j).2] at hj₁
  rw [Int.cast_ofNat] at hk
  obtain ⟨hu,hl,hm⟩ := limits hj
  have hs₁ : (3/2)*(slots j:ℝ)*2^117 ≤ 2^208*((1:ℝ)/2^74) := by
    interval_cases j <;> norm_num [slots,width,height]
  have hn := tiny_bound (linkN_ok m j z a) hc.1.1.1 (ε:=1/2^74)
    hs₁ hx hy
  have hm' := charged (linkM_ok m j z a) hc.1.1.2 hm hx hy
  have hl' := charged (lower_ok m j p z a) hc.2 hl hx hy
  have hu' := tiny_bound (middle_ok m j p a) hc.1.2 hu hx hy
  exact ⟨hd,hj₁,hh,hk,hn,hm',hu',hl'⟩

end
end VortexM2.Ligustrum
