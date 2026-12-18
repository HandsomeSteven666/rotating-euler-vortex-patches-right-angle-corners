import VortexM2.HollyVector

open Filter Set
namespace VortexM2.Holly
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

open Willow (Close)
variable {q : Factors}

structure Norms (E V S : ℂ) (q : Factors) (y : ℝ) : Prop where
  u : Close (E*V) (q.u.eval y) 2 (1/2^84)
  g : Close ((1+E*V)*S) (q.g.eval y) 4 (1/2^75)
  sq : Close (V*V) (q.sq.eval y) 6 (1/2^71)
  vg : Close (V*((1+E*V)*S)) (q.vg.eval y) 6 (1/2^71)
  vu : Close (V*(E*V)) (q.vu.eval y) 2 (1/2^73)

theorem norms {E S : ℂ} (hv : Close V ((q.v m).eval y) 4 (1/2^75))
    (he : Close E (q.e.eval y) (1/2^43) (1/2^87))
    (hs : Close S (((raw q m).eval y:ℂ)+I) 5 (1/2^77))
    (hr : relation m q = true) (hc : limit m q = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    Norms E V S q y := by
  simp only [limit,relation,Bool.and_eq_true] at hc hr
  have v := field_ok (q.v m)
  have f := field_ok q.g
  have u := field_ok q.u
  have h0 := mul_bound (first_ok q) v u hr.1.1.1.1 hy
  have h1 := size_ok hc.1.1.1.1.2 hy
  have h2 := mul_bound (plus_ok q.u) (last_ok m q) f hr.1.1.1.2 hy
  have h3 := size_ok hc.1.1.1.2 hy
  have h4 := mul_bound v v (field_ok q.sq) hr.1.1.2 hy
  have h5 := size_ok hc.1.1.2 hy
  have h6 := mul_bound v f (field_ok q.vg) hr.1.2 hy
  have h7 := size_ok hc.1.2 hy
  have h8 := mul_bound v u (field_ok q.vu) hr.2 hy
  have h9 := size_ok hc.2 hy
  have hu : Close (E*V) (q.u.eval y) 2 (1/2^84) :=
    multiply he hv h0 h1
      (by norm_num) (by norm_num)
  have ho := Willow.same (show ‖(1:ℂ)‖ ≤ 1 by norm_num)
  have hg : Close ((1+E*V)*S) (q.g.eval y) 4 (1/2^75) :=
    multiply (ho.add hu) hs h2
      h3 (by norm_num) (by norm_num)
  exact ⟨hu,hg,
    multiply hv hv h4 h5
      (by norm_num) (by norm_num),
    multiply hv hg h6 h7
      (by norm_num) (by norm_num),
    multiply hv hu h8 h9
      (by norm_num) (by norm_num)⟩

end
end VortexM2.Holly
