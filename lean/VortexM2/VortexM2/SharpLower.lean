import VortexM2.SharpLogs
import VortexM2.SharpWalls

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

theorem positive (hm : 5 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m)
    (hd : d ∈ Span) (ht : t ∈ Icc (37/50*d) (k*d)) (hk : k ≤ 81/100)
    (ha : a ≤ priceSum d) (hb : d ≤ b)
    (h : 0 < 999/1000*(1-k^2)*a - 3814/1000*k^2 - 56/5*b)
    (hp : 0 ≤ a) : 0 < H m G d t := by
  have h0 : LowRange d t := ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right hk hd.1.le)⟩
  have hl := lower hm hu hg hd h0
  have he := short_height hd h0
  have hq := pow_le_pow_left₀ he.1.le ht.2 2
  have hh : 0 ≤ margin d t := mul_nonneg (by norm_num)
    (sub_nonneg.mpr (pow_le_pow_left₀ he.1.le he.2 2))
  have hw := mul_le_mul_of_nonneg_left ha hh
  unfold margin at hl hw
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*Real.pi by positivity)
  linarith only [hl,hw,mul_pos h (sq_pos_of_pos hd.1),hq,mul_le_mul_of_nonneg_left hq hp,
    mul_le_mul_of_nonneg_right hb (sq_nonneg d)]

theorem below5 (hg : G ∈ Cell.band 5) (hd : d ∈ Portion 5) :
    0 < H 5 G d (Cell.bot 5 d) := by
  have h := hd.2
  norm_num [divisor] at h
  have he : d ∈ Ioc 0 (11/100000) := ⟨(span (zone hd)).1,by linarith⟩
  exact positive (by decide) (by decide) hg (span (zone hd)) (bound5 hd).1
    (by norm_num) (price5 he) he.2 (by norm_num) (by norm_num)

theorem below67 (hm : 5 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m)
    (hd : d ∈ Ioc 0 (1/8000)) (ht : t ∈ Icc (37/50*d) (800/1000*d)) : 0 < H m G d t :=
  positive hm hu hg ⟨hd.1,by linarith [hd.2]⟩ ht (by norm_num)
    (price67 hd) hd.2 (by norm_num) (by norm_num)

theorem below8 (hg : G ∈ Cell.band 8) (hd : d ∈ Portion 8) :
    0 < H 8 G d (Cell.bot 8 d) :=
  positive (by decide) (by decide) hg (span (zone hd)) (bound8 hd).1
    (by norm_num) (basic_price (span (zone hd))) (zone hd).2 (by norm_num) (by norm_num)

#print axioms below8

end
end VortexM2.Sharp
