import VortexM2.AxisSource

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

theorem small_N {x v : ℝ} (hx : x ≠ 0) (ha : |x| ≤ 1/100) (hv : |v| ≤ 1/50) :
    kernelN x v ∈ Icc (49/100*x^2) (501/1000*v^2 + x^2/2) := by
  have hc := Tip.cos_small ⟨abs_pos.mpr hx,ha⟩
  rw [sq_abs,Real.cos_abs] at hc
  have hh := Tip.cosh_small ⟨abs_nonneg v,hv⟩
  rw [sq_abs,Real.cosh_abs] at hh
  unfold kernelN
  exact ⟨by linarith only [hc,Real.one_le_cosh v,sq_nonneg x],
    by linarith only [hh,one_sub_cos_le_quad x]⟩

structure Close (d s t y : ℝ) : Prop where
  hp : 0 < d
  hs : 0 < s
  ne : s ≠ d
  t0 : 0 ≤ t
  tu : t ≤ 1/100
  num : kernelN s y ∈ Icc (95/100*s^2) (16/5*(49/100)*d*(s+d))
  dm : kernelDminus d t s y ∈ Icc (49/100*(s-d)^2) (3*(95/100)*(max s d)^2)
  dp : kernelDplus d t s y ∈ Icc (49/100*(s+d)^2) (3*(95/100)*(max s d)^2)

theorem close (h : Target d t) (g : Source m s y) (hs : Regular d s)
    (hx : s ≤ 2*d) (hy : y ≤ 11/10*s) : Close d s t y := by
  have hp := h.arg.1
  have hu := h.arg.2
  have ht := g.angle.1
  have ha : s ≤ 1/100 := by linarith
  have hn := (small_N ht.ne' (by rwa [abs_of_pos ht]) (v:=y)
    (by rw [abs_of_nonneg g.pos]; linarith only [ha,hy])).2
  have hb : kernelN s y ≤ 16/5*(49/100)*d*(s+d) := by
    linarith only [hn,pow_le_pow_left₀ g.pos hy 2,sq_nonneg s,
      mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 3*s+2*d by positivity),mul_pos hp ht,sq_nonneg d]
  have hv : |t-y| ≤ 11/10*max s d := by
    rw [abs_le]
    constructor <;> linarith only [le_max_left s d,le_max_right s d,h.ht.2,g.pos,h.pos,hy,hp]
  have he : |t-y| ≤ 1/50 :=
    hv.trans (by linarith only [max_le (show s ≤ 1/100 from ha) (show d ≤ 1/100 by linarith)])
  have hbound (x : ℝ) (hn : x ≠ 0) (hh : |x| ≤ s+d) :
      kernelN x (t-y) ∈ Icc (49/100*x^2) (3*(95/100)*(max s d)^2) := by
    obtain ⟨hl,hr⟩ := small_N hn (hh.trans (by linarith)) he
    have hx' : |x| ≤ 2*max s d := by linarith only [hh,le_max_left s d,le_max_right s d]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hx' 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at h1 h2
    exact ⟨hl,by linarith only [hr,h1,h2,sq_nonneg (max s d)]⟩
  exact ⟨hp,ht,hs.2.1,h.pos,by linarith [h.ht.2],⟨g.tight ha,hb⟩,
    hbound _ (sub_ne_zero.mpr hs.2.1) (abs_le.mpr ⟨by linarith,by linarith⟩),
    hbound (s+d) (by positivity) (abs_of_pos (by positivity)).le⟩

end
end VortexM2.Axis
