import VortexM2.LimeBounds

open Filter Set
namespace VortexM2.Lime
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def budget (x : ℝ) := if 24 ≤ x then (9:ℝ) else if 1 ≤ x then 480 else 630

theorem budget_cap (x : ℝ) : budget x ≤ 630 := by
  unfold budget
  split_ifs <;> norm_num

theorem budget_mono (ha : a ≤ x) : budget x ≤ budget a := by
  unfold budget
  split_ifs <;> linarith

theorem rate (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc Clover.floor (Clover.ceiling d)) (k : ℕ) (p : Bool) :
    ‖response (Clover.phase m k F d (vertex m F d p) x) (Clover.phase m k F d 1 x)‖ ≤
      budget x := by
  have hh := distances hp hd hx k p
  let r := rad m (F (d*x))
  let c := Clover.direction m k (d*x)
  let u := vertex m F d p
  have he : gap ((r:ℂ)-c) ((1-u)*c) ≤ budget x*(d/m) := by
    rw [budget]
    split
    next h => exact far hh h
    next =>
      split
      next h => exact middle hh h
      next h => exact narrow hh hx.1 (le_of_not_ge h)
  have hv : (r:ℂ)-c ≠ 0 := norm_pos_iff.mp hh.zpos
  rw [gap,show (r:ℂ)-c+(1-u)*c=(r:ℂ)-u*c by ring,mul_comm (budget x)] at he
  apply le_of_mul_le_mul_left _ hh.pos
  rw [Clover.phase,Clover.phase,chord,chord,one_mul,Clover.response_eq hh.pos hv]
  exact he

theorem bound (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc Clover.floor (Clover.ceiling d)) (k : ℕ) (p : Bool) :
    ‖Clover.branch m k F d (vertex m F d p) x‖ ≤ 1266 := by
  let u := vertex m F d p
  let c := Clover.direction m k (d*x)
  let r := rad m (F (d*x))
  have hv := (rate hp hd hx k p).trans (budget_cap x)
  have hc : ‖c‖ = 1 := Ash.direction_norm _ _ _
  have hu : ‖u‖ ≤ 1 := vertex_norm hp hd p
  have hr : ‖(r:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact BoundaryLog.radius m (hp.graph.frame.cap _ (Clover.within hd hx)).1
  have he := (distances hp hd hx k p).pos
  have ha : ‖(r:ℂ)+u*c‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hc,mul_one]
    linarith only [hr,hu]
  have hb : ‖(r:ℂ)+c‖ ≤ 2 := (norm_add_le _ _).trans (by linarith only [hr,hc])
  have ht : ‖(1-u)/((d/m:ℝ):ℂ)*c‖ ≤ 3 := by
    rw [norm_mul,hc,mul_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,
      div_le_iff₀ he]
    exact near hp hd p
  rw [Clover.branch,Clover.form_eq he,Clover.lower]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul, norm_neg]
  exact (add_le_add (mul_le_mul ha hv (norm_nonneg _) (by norm_num))
    (mul_le_mul ht hb (norm_nonneg _) (by norm_num))).trans (by norm_num)

end
end VortexM2.Lime
