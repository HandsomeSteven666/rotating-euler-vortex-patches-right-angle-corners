import VortexM2.ScaleExpSupply
import VortexM2.MomentSumOrders

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

open Orbit (gap)
open Primitive (rad)
variable {C D : ℤ}

def denominator (C D : ℤ) (m : ℕ) : ℤ :=
  let w := (scale:ℤ)^m
  let q := D^m
  scale*(w-q)^2 + 2*q*w*(scale-C)

def numerator (D : ℤ) (m : ℕ) : ℤ :=
  let w := (scale:ℤ)^m
  let q := D^m
  scale*(w^2-q^2)

def normal (m : ℕ) : ℝ := (scale:ℝ)*((scale:ℝ)^m)^2

theorem normal_pos (m : ℕ) : 0 < normal m := by
  have hs := scale_pos
  unfold normal
  positivity

theorem den_eq (C D : ℤ) (m : ℕ) :
    (denominator C D m:ℝ) = gap (read C) ((read D)^m) * normal m := by
  have hs := scale_pos
  simp only [denominator,normal,read,gap,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
    Int.cast_sub,Int.cast_ofNat,div_pow]
  field_simp
  ring

theorem num_eq (D : ℤ) (m : ℕ) :
    (numerator D m:ℝ) = (1-((read D)^m)^2) * normal m := by
  have hs := scale_pos
  simp only [numerator,normal,read,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_sub,div_pow]
  field_simp
  ring

theorem den_pos {F : ℝ → ℝ} {X Y : ℕ → ℝ}
    (h : Orbit.Values m F s (read C) (read D) X Y) : (0:ℝ) < denominator C D m := by
  have hs := Orbit.range h.site
  have hp := hs.1
  have ha := Orbit.separated hs.1 (show s/3 ≤ min s (2*Real.pi-s) from
    le_min (by linarith only [hs.1]) (by linarith only [hs.1,hs.2]))
  have hr := h.interval_exact
  have hx : (rad m (F s))^m ∈ Icc (0:ℝ) 1 := ⟨pow_nonneg hr.1 _,pow_le_one₀ hr.1 hr.2⟩
  have ht := h.interval
  have hu : (read D)^m ∈ Icc (0:ℝ) 1 := ⟨pow_nonneg ht.1 _,pow_le_one₀ ht.1 ht.2⟩
  have hh := Orbit.gap_cost hx hu h.phase.1
    (Orbit.powers h.order.2 hr ht h.radial) h.phase.2
  have hl := Orbit.gap_floor ha hs hx.1
  have hv := Orbit.half hl hh
  rw [den_eq]
  exact mul_pos ((half_pos (lt_of_lt_of_le (by positivity : 0 < s^2/162) hl)).trans_le hv)
    (normal_pos m)

end
end VortexM2.ScaleExp
