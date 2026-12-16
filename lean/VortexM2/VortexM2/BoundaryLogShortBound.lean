import VortexM2.BoundaryLogPieceBound

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

theorem pair_site (hm : 1 ≤ m) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi)
    (hs : s ∈ Ioc 0 Real.pi) (h : s ≤ 2*d) (k : ℕ) :
    |nearPair (mfoldPolarPoint m d (F d)) (polarUnit (Orbit.angle m k s)) (rad m (F s))| ≤
      2048*(d/m)*(1+Real.log (2*d/s)) := by
  have ht := (hf.cap d hd).1
  have hu := motion_le m d ht
  have hv := step_le m hd.1.le ht (hf.cap d hd).2.2
  have hu' : ‖conj (mfoldPolarPoint m d (F d))‖ ≤ 1 := by rwa [Complex.norm_conj]
  have hv' : ‖1-conj (mfoldPolarPoint m d (F d))‖ ≤ 6*d/m := by
    rwa [← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj]
  have hy : F s ∈ Icc 0 (5*s) := ⟨(hf.cap s hs).1,(hf.cap s hs).2.2⟩
  rw [nearPair]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  exact (add_le_add (piece_site hm hs h hy k hu hv)
    (piece_site hm hs h hy k hu' hv')).trans_eq (by ring)

def major (d s : ℝ) := 6144/d*(1+Real.log (2*d)-Real.log s)

theorem short_bound (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi)
    (hs : s ∈ Ioc 0 Real.pi) (h : s ≤ 2*d) :
    |shortDensity m F d s| ≤ major d s := by
  have hv : 1 ≤ m := by have := hm.1;omega
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hh : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  have hd' := hd.1
  have hg := Real.log_nonneg ((one_le_div hs.1).mpr h)
  rw [shortDensity,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)/d^2)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun k _ => pair_site hv hf hd hs h k)) (by positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,major,add_sub_assoc,
    ← Real.log_div (by positivity : 2*d ≠ 0) hs.1.ne']
  calc
    _ = 2048*m/d*(1+Real.log (2*d/s)) := by field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith only [hh]) hd'.le) (by positivity)

end
end VortexM2.BoundaryLog
