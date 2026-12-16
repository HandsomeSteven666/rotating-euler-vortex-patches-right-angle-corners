import VortexM2.ScaleExpTurn

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

variable {a b : ℝ} {C B D : ℤ}

theorem packet_err (h : Orbit.Ray s a b r (read C) (read B) (read D)) :
    |Orbit.main (read C) (read B) (read D) - read (packet C B D)| ≤ 1/2^200 := by
  have he : |4*read C*read B| ≤ 4 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact (mul_le_of_le_one_right (by positivity) h.sin).trans
      (mul_le_of_le_one_right (by norm_num) h.cos)
  have ht : |Orbit.main (read C) (read B) (read D) - approx C B D| ≤
      1*(1/2^211) + 4*(1/2^212) := by
    rw [Orbit.main,approx,add_sub_add_comm,← mul_sub,← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (Orbit.weight_le h.cos) (drift_cost h) (abs_nonneg _) zero_le_one)
      (mul_le_mul he (skew_cost h) (abs_nonneg _) (by norm_num))
  exact (abs_sub_le _ _ _).trans ((add_le_add ht (packet_cost C B D)).trans (by norm_num [scale]))

def area (A : Wall.Poly) (m n : ℕ) :=
  ∑ k ∈ Finset.range m, packet (horizontal m n k) (vertical m n k) (radial A m n)

theorem area_err {A : Wall.Poly} {F : ℝ → ℝ} (h : Good m F A s n) :
    |Orbit.approximation m (fun k => read (horizontal m n k)) (fun k => read (vertical m n k))
      (read (radial A m n)) - read (area A m n)| ≤ 1/2^60 := by
  have he := Finset.sum_le_sum (s:=Finset.range m)
    fun k hk => packet_err (Orbit.Values.ray h (Finset.mem_range.mp hk))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  have hh : (m:ℝ) ≤ 3 := by exact_mod_cast (Orbit.Values.order h).2
  rw [Orbit.approximation,show read (area A m n) = (area A m n:ℝ)/scale from rfl,
      area,Int.cast_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (he.trans
    ((mul_le_mul_of_nonneg_right hh (by positivity)).trans (by norm_num)))

end
end VortexM2.ScaleExp
