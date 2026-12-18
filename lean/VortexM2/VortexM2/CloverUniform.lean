import VortexM2.CloverPrimitive

open Filter Set
namespace VortexM2.Clover
noncomputable section
open Sector
open BoundaryLog
open Primitive (rad)
open Graded (place table)
open Complex (log)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

theorem response_eq (he : 0 < e) (hw : W ≠ 0) (Z : ℂ) :
    e*‖response (Z/(e:ℂ)) (W/(e:ℂ))‖ = ‖Z‖*‖log Z-log W‖ := by
  have hh := congrArg norm (log_sub he hw Z)
  rw [phi,← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he] at hh
  exact hh.symm

theorem scaled_gap (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (h : s ≤ 2*d)
    (hy : y ∈ Icc 0 (5*s)) (k : ℕ) (hv : ‖1-u‖ ≤ 6*(d/m)) :
    let z := polarUnit (Orbit.angle m k s)
    let r := (rad m y:ℂ)
    ‖r-u*z‖*‖log (r-u*z)-log (r-z)‖ ≤ 32*(d/m)*(14+Real.log (2*d/s)) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hd : 0 < d := by linarith only [hs.1,h]
  let z := polarUnit (Orbit.angle m k s)
  have ht : ‖(1-u)*z‖ ≤ 6*(d/m) := by rw [norm_mul,polarUnit_norm,mul_one];exact hv
  obtain ⟨hb,hz,hg⟩ := close_ray hm hs h hy k
  have hh := close_gap (div_pos hd hp) ht hb hz ((one_le_div hs.1).mpr h) hg
  rw [show (rad m y:ℂ)-polarUnit (Orbit.angle m k s)+(1-u)*z =
      (rad m y:ℂ)-u*z by unfold z;ring] at hh
  exact hh

theorem log_bound (hx : floor ≤ x) (hd : 0 < d) : Real.log (2*d/(d*x)) ≤ 81 := by
  have hp := floor_pos.trans_le hx
  have hh : 2*d/(d*x) ≤ 2^81 := by
    rw [div_le_iff₀ (by positivity)]
    rw [floor] at hx
    linarith only [mul_le_mul_of_nonneg_left hx hd.le]
  refine (Real.log_le_log (by positivity) hh).trans ?_
  rw [Real.log_pow]
  push_cast
  linarith only [Real.log_two_lt_d9]

theorem uniform (hm : 2 ≤ m) (hg : Bridge.Frame P F M) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc floor (ceiling d)) (k : ℕ) (hv : ‖1-u‖ ≤ 6*(d/m)) :
    let z := polarUnit (Orbit.angle m k (d*x))
    let r := rad m (F (d*x))
    ‖response (chord (d/m) u z r) (chord (d/m) 1 z r)‖ ≤ 2^15 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn : 1 ≤ m := by omega
  have he := div_pos hd.1 hp
  have hs := within hd hx
  have hy : F (d*x) ∈ Icc (0:ℝ) (5*(d*x)) := ⟨(hg.cap _ hs).1,(hg.cap _ hs).2.2⟩
  simp only [chord,one_mul]
  apply le_of_mul_le_mul_left _ he
  rw [response_eq he (boundary hm hs k F)]
  rcases le_or_gt (d*x) (2*d) with h|h
  · refine (scaled_gap hn hs h hy k hv).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (log_bound hx.1 hd.1) he.le,he]
  have hu : d*x ≤ 96*d := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hx.2.trans (ceiling_le hd.1)) hd.1.le
  have hl : d/m ≤ (d*x/2)/m := div_le_div_of_nonneg_right (by linarith only [h]) hp.le
  have hh : d*x ≤ 2*(d*x/2) := by linarith
  have hr := scaled_gap hn hs hh hy k (hv.trans (mul_le_mul_of_nonneg_left hl (by norm_num)))
  rw [show 2*(d*x/2) = d*x by ring,div_self hs.1.ne',Real.log_one] at hr
  have ha : (d*x/2)/m ≤ 48*(d/m) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hu]) hp.le
  exact hr.trans (by linarith only [ha,he])

end
end VortexM2.Clover
