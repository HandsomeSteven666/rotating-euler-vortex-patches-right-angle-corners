import VortexM2.FastQEdgeKernel

open Set MeasureTheory Filter
namespace VortexM2.FastQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {p' : Poly} {i k n : ℕ} {A : Poly} {c : List ℕ}

open Fine (scale scale_pos)
variable {H : Poly}

theorem fac_pos : 0 < (fac:ℝ) := by
  exact_mod_cast Nat.factorial_pos 32

theorem fac_ratio (hn : n+1 ≤ 32) :
    ((fac/(n+1):ℕ):ℝ) = (fac:ℝ)/((n:ℝ)+1) := by
  have hh : fac / (n+1) * (n+1) = fac :=
    Nat.div_mul_cancel (Nat.dvd_factorial (by omega) hn)
  rw [eq_div_iff (by positivity)]
  exact_mod_cast hh

theorem accum_eq (X : ℤ) (hm : n + H.length ≤ 32) :
    (accumulate X H n:ℝ) =
      Density.accum H n ((X:ℝ)/scale) * ((fac:ℝ)*(scale:ℝ)^32) := by
  induction H generalizing n with
  | nil => simp [accumulate,Density.accum]
  | cons a p ih =>
    rw [List.length_cons] at hm
    have he : (scale:ℝ)^32 = (scale:ℝ)^(n+1) * (scale:ℝ)^(32-(n+1)) := by
      rw [← pow_add,Nat.add_sub_of_le (by omega)]
    rw [accumulate,Int.cast_add,ih (by omega),Density.accum,add_mul]
    congr 1
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    rw [fac_ratio (n:=n) (by omega), he, div_pow]
    have hs := scale_pos
    field_simp
    ring

theorem norm_size : (0:ℝ) < size := by
  have hh := fac_pos
  have hu : (0:ℝ) < Density.unit := by norm_num [Density.unit]
  have hs := scale_pos
  unfold size
  push_cast
  positivity

theorem acc_eq (hm : H.length ≤ 32) (j : ℕ) :
    (acc H j:ℝ) = Density.endpoint H (PlaneFit.top j) * (size:ℝ) := by
  rw [acc,accum_eq _ (by omega),Density.endpoint]
  have he : (((88*(LogFit.shiftCode (Fine.zi j) PlaneFit.logTop:ℤ)-scale:ℤ):ℝ)/scale) =
      Density.coord (PlaneFit.top j) := by
    unfold Density.coord PlaneFit.top
    push_cast
    rw [sub_div,div_self scale_pos.ne',mul_div_assoc]
  rw [he,size]
  push_cast
  have hs : (0:ℝ) < Density.unit := by norm_num [Density.unit]
  field_simp
  ring

end
end VortexM2.FastQ
