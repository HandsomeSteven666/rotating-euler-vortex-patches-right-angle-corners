import VortexM2.GlobalQData

open Set MeasureTheory Filter
namespace VortexM2.GlobalQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Fine (scale scale_pos)
variable {k n j : ℕ} {A L : Poly} {c : List ℕ}

def arg (n : ℕ) : ℝ := 2*((n:ℝ)/scale)

def raw (A : Poly) (n : ℕ) : ℤ :=
  (FastQ.fold n (offset n) (digits A):ℤ) - offset n

theorem coeff_eq (ha : Atlas.test A = true) (x : ℝ) :
    val (coeff A) x = (den A:ℝ) * mellinQ (Hol.source A) (2*x) := by
  have he : 192*x = Atlas.point 0 (2*x) := by
    norm_num [Atlas.point,Atlas.center,Atlas.radius]
    ring
  rw [coeff,lift_val,FastQ.read_eval ha,he,Atlas.vector_val,den]
  push_cast
  ring

theorem dom (h : 2*n ≤ scale) : (n:ℝ)/scale ∈ Icc (0:ℝ) (1/2) := by
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ scale_pos (by norm_num), one_mul,mul_comm]
  exact_mod_cast h

theorem raw_error (ha : Atlas.test A = true) (ht : test A = true)
    (hn : 2*n ≤ scale) :
    |(den A:ℝ) * mellinQ (Hol.source A) (arg n) - raw A n| ≤ 4 := by
  rw [test,decide_eq_true_eq] at ht
  have hh := fold_error (digits A) rfl (dom hn)
  rw [ht.1, coeff_eq ha] at hh
  rwa [arg,raw,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

theorem den_lower (ht : test A = true) : (4:ℝ) * scale ≤ den A := by
  rw [test,decide_eq_true_eq] at ht
  exact_mod_cast ht.2

theorem den_pos (ht : test A = true) : (0:ℝ) < den A :=
  (mul_pos (by norm_num) scale_pos).trans_le (den_lower ht)

end
end VortexM2.GlobalQ
