import VortexM2.FlatTransfer

open Set MeasureTheory Filter
namespace VortexM2.Flat
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

theorem log_scale (hd : 0 < d) (hx : x ≠ 0) (v : ℝ) :
    Real.log (norm2 (d*x) (d*v)) = 2*Real.log d + Real.log (norm2 x v) := by
  rw [show norm2 (d*x) (d*v) = d^2 * norm2 x v by unfold norm2;ring,
    Real.log_mul (by positivity) (norm_pos hx _).ne',Real.log_pow,Nat.cast_ofNat]

theorem scale (hd : 0 < d) (hu : 0 < u) (hne : u ≠ 1) (p v : ℝ) :
    plain d (d*p) (d*u) (d*v) = M2Tail.euclidean p u v := by
  have hh : 2*(d*p)/(d*u)*mellinC (d*v/(d*u)) = 4*p*v/(u^2+v^2) := by
    have hp : 0 < u^2+v^2 := by positivity
    rw [mul_div_mul_left _ _ hd.ne',mellinC]
    have hq : 0 < 1+(v/u)^2 := by positivity
    field_simp
    ring
  rw [plain,flatW,hh,show d*u-d=d*(u-1) by ring,show d*u+d=d*(u+1) by ring,← mul_sub,
    log_scale hd hu.ne',log_scale hd (sub_ne_zero.mpr hne),log_scale hd (add_pos hu zero_lt_one).ne']
  have he : norm2 (u-1) (p-v) = (u-1)^2+(v-p)^2 := by unfold norm2;ring
  have hf : norm2 (u+1) (p-v) = (u+1)^2+(v-p)^2 := by unfold norm2;ring
  rw [he,hf,norm2,M2Tail.euclidean]
  ring

def slice (G : ℝ → ℝ) (d u : ℝ) :=
  M2Tail.column (G d/d) u (G (d*u)/(d*u))

def localIntegral (G : ℝ → ℝ) (d : ℝ) := ∫ u in (0:ℝ)..R, slice G d u

theorem slice_eq (hd : 0 < d) (hu : 0 < u) (hne : u ≠ 1) (G : ℝ → ℝ) :
    column d (G d) (d*u) (G (d*u)) = d * slice G d u := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=G (d*u)/d)
    (plain d (G d) (d*u)) d
  rw [smul_eq_mul,mul_zero,mul_div_cancel₀ _ hd.ne'] at he
  rw [column,← he,slice,M2Tail.column,show u*(G (d*u)/(d*u))=G (d*u)/d by field_simp;ring]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  simpa only [mul_div_cancel₀ _ hd.ne'] using scale hd hu hne (G d/d) v

theorem scaled (hd : 0 < d) (G : ℝ → ℝ) :
    (fun u => column d (G d) (d*u) (G (d*u))) =ᵐ[volume.restrict (Ioc 0 R)]
      (fun u => d*slice G d u) := by
  have hh : ∀ᵐ u ∂volume.restrict (Ioc 0 R), u ≠ 1 := ae_restrict_of_ae (by rw [ae_iff];simp)
  filter_upwards [hh,ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with u hn hu
  exact slice_eq hd hu.1 hn G

theorem scale_out (hd : 0 < d) (G : ℝ → ℝ) :
    (∫ s in (0:ℝ)..start d, column d (G d) s (G s)) = d^2*localIntegral G d := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=R)
    (fun s => column d (G d) s (G s)) d
  rw [smul_eq_mul,mul_zero,mul_comm d R,← start] at he
  rw [← he,intervalIntegral.integral_of_le rp.le,integral_congr_ae (scaled hd G),
    integral_const_mul,localIntegral,intervalIntegral.integral_of_le rp.le]
  ring

end
end VortexM2.Flat
