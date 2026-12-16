import VortexM2.ScaleExpDivisor

open Set
namespace VortexM2.ScaleExp
noncomputable section
open Fine (scale scale_pos)
variable {s r t x y : ℝ} {z u v : ℂ} {m k n j d : ℕ}

variable {C D : ℤ}

def top (C D : ℤ) (m : ℕ) : ℤ :=
  let d := denominator C D m
  D^2 * (d + numerator D m) - (scale:ℤ)^2 * d

def bottom (C D : ℤ) (m : ℕ) : ℤ := scale*denominator C D m
def rimCode (C D : ℤ) (m : ℕ) := top C D m / bottom C D m
def edge (A : Wall.Poly) (m n : ℕ) := rimCode (cosine n) (radial A m n) m

theorem rim_eq (hd : (0:ℝ) < denominator C D m) :
    (top C D m:ℝ)/bottom C D m/scale = Orbit.rimEval m (read C) (read D) := by
  have hn := normal_pos m
  have hs := scale_pos
  have hh : (numerator D m:ℝ)/denominator C D m =
      (1-((read D)^m)^2)/Orbit.gap (read C) ((read D)^m) := by
    rw [num_eq,den_eq,mul_div_mul_right _ _ hn.ne']
  rw [Orbit.rimEval,← hh]
  simp only [top,bottom,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_add,Int.cast_sub,read]
  field_simp
  ring_nf
  exact Or.inl trivial

theorem rim_floor (hd : (0:ℝ) < denominator C D m) :
    |Orbit.rimEval m (read C) (read D) - read (rimCode C D m)| ≤ 1/scale := by
  have hs := scale_pos
  have hp : (0:ℝ) < bottom C D m := by
    rw [bottom, Int.cast_mul, Int.cast_natCast]
    exact mul_pos hs hd
  have he := div_le_div_of_nonneg_right (GlobalQ.floor_cost (i:=top C D m) hp) hs.le
  rw [← abs_of_pos hs,← abs_div,sub_div,abs_of_pos hs,rim_eq hd] at he
  exact he

theorem upgrade {u v : ℝ} (hs : s ∈ Icc Tail.cut Real.pi)
    (he : s*|x-u| ≤ 1/2^55) (hf : |u-v| ≤ 1/2^60) :
    s*|x-v| ≤ 1/2^54 := by
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ u _) (Orbit.range hs).1.le).trans ?_
  rw [mul_add]
  exact (add_le_add he (mul_le_mul (hs.2.trans Real.pi_lt_four.le) hf
    (abs_nonneg _) (by norm_num))).trans (by norm_num)

theorem accurate_edge {A : Wall.Poly} {F : ℝ → ℝ}
    (hg : ∀ s ∈ Icc Tail.cut Real.pi, ∀ n, GlobalQ.Close s n → Good m F A s n) :
    MomentSum.Accurate (Moments.edge m F) (edge A m) := by
  intro s hs n hn
  have h := hg s hs n hn
  have ht := Orbit.Values.estimates h
  exact ⟨upgrade hs ht.2.1 ((rim_floor (den_pos h)).trans (by norm_num [scale])),ht.2.2⟩

theorem edge_two :
    MomentSum.Accurate (Moments.edge 2 initialNewtonProfile) (edge Density.a2 2) :=
  accurate_edge (fun _ hs _ hn => two hs hn)

theorem edge_three :
    MomentSum.Accurate (Moments.edge 3 Solo.F) (edge Density.a3 3) :=
  accurate_edge (fun _ hs _ hn => three hs hn)

end
end VortexM2.ScaleExp
