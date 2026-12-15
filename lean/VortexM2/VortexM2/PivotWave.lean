import VortexM2.PivotFactors
import VortexM2.PivotSeries

open Set MeasureTheory Filter
namespace VortexM2.Pivot
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

def wave (d t s y : ℝ) :=
  lin d t s y + d/s*lin d t s y^2 * rem (d/s*lin d t s y)

theorem side (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) (t y : ℝ) :
    0 < kernelN s y ∧ 0 < kernelDminus d t s y ∧ 0 < kernelDplus d t s y := by
  obtain ⟨ha,hb,hc⟩ := regular_cos_angles (Ioc_subset_Icc_self hd) hs.1 hs.2.1 hs.2.2
  exact ⟨sub_pos.mpr (ha.trans_le (Real.one_le_cosh _)),
    sub_pos.mpr (hb.trans_le (Real.one_le_cosh _)),
    sub_pos.mpr (hc.trans_le (Real.one_le_cosh _))⟩

theorem arg_lt (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) (t y : ℝ) :
    d/s*lin d t s y < 1 := by
  obtain ⟨hn,hm,hp⟩ := side hd hs t y
  rw [← sub_pos,product hd.1 hs.1.1 hn]
  have := decay_pos t
  positivity

theorem wave_eq (hd : d ∈ Ioc 0 Real.pi) (hs : Regular d s) (t y : ℝ) :
    kernelW d t s y = d/s * wave d t s y := by
  obtain ⟨hn,hm,hp⟩ := side hd hs t y
  have hw := log_id (arg_lt hd hs t y)
  have he := decay_pos t
  rw [product hd.1 hs.1.1 hn,Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) hn.ne',Real.log_div (by positivity) hn.ne',
    Real.log_mul he.ne' hm.ne',Real.log_mul he.ne' hp.ne',decay,Real.log_exp] at hw
  rw [kernelW,wave]
  linarith only [hw]

end
end VortexM2.Pivot
