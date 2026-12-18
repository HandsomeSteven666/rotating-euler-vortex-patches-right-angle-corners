import VortexM2.CloverCurve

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

theorem divide_slit (he : 0 < e) (hz : Z ∈ Complex.slitPlane) :
    Z/(e:ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff,Complex.div_ofReal_re,Complex.div_ofReal_im]
  exact (Complex.mem_slitPlane_iff.mp hz).imp (fun hh => div_pos hh he)
    (fun hh => div_ne_zero hh he.ne')

theorem base_safe (hm : 2 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (hr : 0 ≤ r)
    (he : 0 < e) (k : ℕ) :
    chord e 1 (polarUnit (Orbit.angle m k s)) r ∈ Complex.slitPlane := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hh : Clear (s/(4*m)) ((r:ℂ)-polarUnit (Orbit.angle m k s)) := by
    intro a ha
    have ht := separation (m:=m) (by omega) hs k (add_nonneg hr ha)
    rw [Complex.ofReal_add,add_sub_right_comm] at ht
    exact ht
  rw [chord,one_mul]
  apply divide_slit he
  apply hh.slit
  have := hs.1
  rw [sub_self,norm_zero]
  positivity

theorem radius_allowed (he : 0 < e) (hr : ‖Z‖ = r) :
    Allowed (((r:ℂ)-Z)/(e:ℂ)) := by
  have hl := (le_abs_self _).trans ((Complex.abs_re_le_norm Z).trans_eq hr)
  by_cases h : (r:ℂ) = Z
  · left
    rw [h,sub_self,zero_div]
  right
  apply divide_slit he
  rw [Complex.mem_slitPlane_iff,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  by_contra! hn
  apply h
  apply Complex.ext
  · rw [Complex.ofReal_re]
    linarith only [hl,hn.1]
  · rw [Complex.ofReal_im]
    linarith only [hn.2]

theorem allowed_center (hm : 2 ≤ m) (hd : d ∈ Ioc 0 Real.pi) (hs : s ∈ Ioc 0 Real.pi)
    (he : 0 < e) (F : ℝ → ℝ) (k : ℕ) (hx : x = s+d ∨ x = s-d) :
    Allowed (((rad m (F s):ℂ)-Primitive.center m k x (F d))/(e:ℂ)) := by
  have hu : 0 < rad m (F s) := Real.exp_pos _
  have hv : 0 < rad m (F d) := Real.exp_pos _
  by_cases hz : s = d
  · subst s
    apply radius_allowed he
    rw [BoundaryLog.center,norm_mul,polarUnit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hv]
  have hp : 0 < |s-d| := abs_pos.mpr (sub_ne_zero.mpr hz)
  have ht : Away |s-d| x := by
    rcases hx with rfl|rfl
    · rw [Away,abs_of_pos (add_pos hs.1 hd.1)]
      constructor
      · rw [abs_le]
        constructor <;> linarith only [hs.1,hd.1]
      rw [le_sub_comm,abs_le]
      constructor <;> linarith only [hs.1,hd.1,hs.2,hd.2]
    · refine ⟨le_rfl,?_⟩
      have hl : |s-d| ≤ Real.pi := by
        rw [abs_le]
        constructor <;> linarith only [hs.1,hd.1,hs.2,hd.2]
      linarith only [hl]
  have hc : Clear (|s-d| * rad m (F d)/(4*m))
      ((rad m (F s):ℂ)-Primitive.center m k x (F d)) := by
    intro a ha
    have hh := orbit_gap (m:=m) (by omega) hp ht hv.le (add_nonneg hu.le ha) k
    rw [Complex.ofReal_add,add_sub_right_comm] at hh
    rw [BoundaryLog.center]
    exact hh
  right
  apply divide_slit he
  apply hc.slit
  rw [sub_self,norm_zero]
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  positivity

end
end VortexM2.Clover
