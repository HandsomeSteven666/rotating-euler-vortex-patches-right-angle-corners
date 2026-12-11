import VortexM2.RatLogScaled

open Set
namespace VortexM2.RatInterval

def logTaylorErr (q : ℚ) (n : ℕ) : ℚ := |1-q|^(n+1)/(1-|1-q|)

theorem logTaylorTight_sound {q : ℚ} (hq : (q:ℝ)∈Icc (1/2:ℝ) (3/2)) (n : ℕ) :
    |Real.log (q:ℝ)-(logTaylorRat q n:ℝ)|≤(logTaylorErr q n:ℝ) := by
  have h : |1-(q:ℝ)| < 1 := abs_lt.mpr ⟨by linarith [hq.2],by linarith [hq.1]⟩
  have H := Real.abs_log_sub_add_sum_range_le h n
  rw [show (1:ℝ)-(1-(q:ℝ))=(q:ℝ) by ring] at H
  unfold logTaylorRat logTaylorErr
  push_cast
  rw [sub_neg_eq_add,add_comm]
  exact H

def logGridTight (bits n : ℕ) (a : RatInterval) : RatInterval :=
  let q := a.midpoint
  ((point (logTaylorRat q n)).widen ((a.hi-a.lo)/a.lo+logTaylorErr q n)).snap bits

theorem logGridTight_sound (bits n : ℕ) {a : RatInterval} {x : ℝ} (hx : a.Encloses x)
    (hp : 0<a.lo) (hq₀ : (1/2:ℚ)≤a.midpoint) (hq₁ : a.midpoint≤3/2) :
    (logGridTight bits n a).Encloses (Real.log x) := by
  have hq : (a.midpoint:ℝ)∈Set.Icc (1/2:ℝ) (3/2) :=
    ⟨by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr hq₀),
     by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr hq₁)⟩
  have hlo : 0<(a.lo:ℝ) := by exact_mod_cast hp
  have hab : a.lo≤a.hi := by exact_mod_cast hx.1.trans hx.2
  have hqxy := midpoint_le_bounds (a:=a) hab
  have hqX : (a.midpoint:ℝ)∈Icc (a.lo:ℝ) (a.hi:ℝ) :=
    ⟨by exact_mod_cast hqxy.1,by exact_mod_cast hqxy.2⟩
  have one_side {u v : ℝ} (hu : u∈Icc (a.lo:ℝ) (a.hi:ℝ)) (hv : v∈Icc (a.lo:ℝ) (a.hi:ℝ)) :
      Real.log u-Real.log v≤((a.hi:ℝ)-a.lo)/a.lo := by
    have hvp : 0<v := hlo.trans_le hv.1
    rw [←Real.log_div (hlo.trans_le hu.1).ne' hvp.ne']
    have H := Real.log_le_sub_one_of_pos (div_pos (hlo.trans_le hu.1) hvp)
    rw [show u/v-1=(u-v)/v by field_simp] at H
    refine H.trans ((div_le_div_of_nonneg_right (by linarith [hu.2,hv.1] : u-v≤(a.hi:ℝ)-a.lo)
      hvp.le).trans ?_)
    exact div_le_div_of_nonneg_left (by linarith [hu.1,hu.2]) hlo hv.1
  have hd : |Real.log x-Real.log (a.midpoint:ℝ)|≤((a.hi:ℝ)-a.lo)/a.lo :=
    abs_le.mpr ⟨by linarith [one_side hqX hx],one_side hx hqX⟩
  apply encloses_snap
  apply encloses_widen (encloses_point _)
  push_cast
  rw [show Real.log x-(logTaylorRat a.midpoint n:ℝ) =
    (Real.log x-Real.log (a.midpoint:ℝ))+
      (Real.log (a.midpoint:ℝ)-(logTaylorRat a.midpoint n:ℝ)) by ring]
  exact (abs_add_le _ _).trans (add_le_add hd (logTaylorTight_sound hq n))

#print axioms logGridTight_sound
end VortexM2.RatInterval
