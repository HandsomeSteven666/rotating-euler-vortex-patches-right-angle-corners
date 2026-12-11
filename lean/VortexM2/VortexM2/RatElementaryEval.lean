import VortexM2.RatIntervalGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace VortexM2.RatInterval

def midpoint (a : RatInterval) : ℚ := (a.lo+a.hi)/2

theorem midpoint_le_bounds {a : RatInterval} (h : a.lo≤a.hi) :
    a.lo≤a.midpoint ∧ a.midpoint≤a.hi := by
  unfold midpoint
  constructor <;> linarith

def expErr (q : ℚ) (n : ℕ) : ℚ := 2*|q|^n/(n.factorial:ℚ)

def expGrid (bits n : ℕ) (a : RatInterval) : RatInterval :=
  (⟨expTaylorRat a.lo n-expErr a.lo n,expTaylorRat a.hi n+expErr a.hi n⟩ : RatInterval).snap bits

theorem expGrid_sound (bits n : ℕ) {a : RatInterval} {x : ℝ} (hx : a.Encloses x)
    (hlo : |a.lo|/(n.succ:ℚ)≤1/2) (hhi : |a.hi|/(n.succ:ℚ)≤1/2) :
    (expGrid bits n a).Encloses (Real.exp x) := by
  have hL := rational_exp_taylor_general n (q:=a.lo) (by simpa only [Rat.cast_abs,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr hlo))
  have hU := rational_exp_taylor_general n (q:=a.hi) (by simpa only [Rat.cast_abs,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr hhi))
  apply encloses_snap
  unfold Encloses expErr
  push_cast
  constructor
  · have h := Real.exp_le_exp.mpr hx.1
    linarith [(abs_le.mp hL).1]
  · have h := Real.exp_le_exp.mpr hx.2
    linarith [(abs_le.mp hU).2]

theorem abs_cos_sub_bound (x y : ℝ) : |Real.cos x-Real.cos y|≤|x-y| := by
  rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have h1 := Real.abs_sin_le_one ((x+y)/2)
  have h2 := Real.abs_sin_le_abs (x:=(x-y)/2)
  have h := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  rw [one_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
  nlinarith

def cosGrid (bits n : ℕ) (a : RatInterval) : RatInterval :=
  let q := a.midpoint
  ((point (cosTaylorRat q n)).widen ((a.hi-a.lo)/2+expErr q n)).snap bits

theorem cosGrid_sound (bits n : ℕ) {a : RatInterval} {x : ℝ} (hx : a.Encloses x)
    (hq : |a.midpoint|/(n.succ:ℚ)≤1/2) : (cosGrid bits n a).Encloses (Real.cos x) := by
  have H := rational_cos_taylor_error n (q:=a.midpoint) (by simpa only [Rat.cast_abs,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr hq))
  have hd : |x-(a.midpoint:ℝ)|≤((a.hi:ℝ)-a.lo)/2 := by
    unfold midpoint
    push_cast
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hc := (abs_cos_sub_bound x (a.midpoint:ℝ)).trans hd
  apply encloses_snap
  apply encloses_widen (encloses_point _)
  unfold expErr
  push_cast
  have he : Real.cos x-(cosTaylorRat a.midpoint n:ℝ) =
      (Real.cos x-Real.cos (a.midpoint:ℝ))+
      (Real.cos (a.midpoint:ℝ)-(cosTaylorRat a.midpoint n:ℝ)) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hc H)

def coshGrid (bits n : ℕ) (a : RatInterval) : RatInterval :=
  mulGrid bits (addGrid bits (expGrid bits n a) (expGrid bits n a.neg)) (point (1/2))

theorem coshGrid_sound (bits n : ℕ) {a : RatInterval} {x : ℝ} (hx : a.Encloses x)
    (hlo : |a.lo|/(n.succ:ℚ)≤1/2) (hhi : |a.hi|/(n.succ:ℚ)≤1/2) :
    (coshGrid bits n a).Encloses (Real.cosh x) := by
  rw [Real.cosh_eq,div_eq_mul_inv]
  have hy := expGrid_sound bits n (encloses_neg hx)
    (by simpa [neg] using hhi) (by simpa [neg] using hlo)
  exact encloses_mulGrid (encloses_addGrid (expGrid_sound bits n hx hlo hhi) hy bits)
    (by convert encloses_point (1/2) using 1; norm_num) bits

def logGrid (bits n : ℕ) (a : RatInterval) : RatInterval :=
  let q := a.midpoint
  ((point (logTaylorRat q n)).widen ((a.hi-a.lo)/a.lo+(1/2:ℚ)^n)).snap bits

theorem logGrid_sound (bits n : ℕ) {a : RatInterval} {x : ℝ} (hx : a.Encloses x)
    (hp : 0<a.lo) (hq₀ : (1/2:ℚ)≤a.midpoint) (hq₁ : a.midpoint≤3/2) :
    (logGrid bits n a).Encloses (Real.log x) := by
  have hq : (a.midpoint:ℝ)∈Set.Icc (1/2:ℝ) (3/2) :=
    ⟨by simpa only [Rat.cast_abs,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr hq₀),
     by simpa only [Rat.cast_abs,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr hq₁)⟩
  have hab : a.lo≤a.hi := by exact_mod_cast hx.1.trans hx.2
  have hqr := midpoint_le_bounds hab
  have H := rational_log_taylor_of_enclosure (q:=a.midpoint) hq
    (by exact_mod_cast hp) (show x∈Set.Icc (a.lo:ℝ) (a.hi:ℝ) from hx)
    ⟨by exact_mod_cast hqr.1,by exact_mod_cast hqr.2⟩ n
  apply encloses_snap
  apply encloses_widen (encloses_point _)
  push_cast
  exact H

#print axioms expGrid_sound
#print axioms coshGrid_sound
#print axioms logGrid_sound
end VortexM2.RatInterval
