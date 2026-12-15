import VortexM2.BridgeCancel

open Set MeasureTheory Filter
namespace VortexM2.Bridge
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ} {c : List ℚ}

def plane (m : ℕ) (d p u v : ℝ) :=
  weight m (d*v) * K m d (d*p) (d*u) (d*v)

def window (m : ℕ) (G : ℝ → ℝ) (d : ℝ) :=
  ∫ u in (0:ℝ)..R, ∫ v in (0:ℝ)..G (d*u)/d, plane m d (G d/d) u v

theorem inner_eq (m : ℕ) (G : ℝ → ℝ) (hd : 0 < d) (u : ℝ) :
    Sector.inner m d (d*u) (G (d*u)) (G d) =
      d * ∫ v in (0:ℝ)..G (d*u)/d, plane m d (G d/d) u v := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=G (d*u)/d)
    (fun y => weight m y * K m d (G d) (d*u) y) d
  rw [smul_eq_mul,mul_zero,mul_div_cancel₀ _ hd.ne'] at he
  simp only [plane,mul_div_cancel₀ _ hd.ne',Sector.inner]
  exact he.symm

theorem window_eq (hm : m = 2 ∨ m = 3) (h : Tiny d) (G : ℝ → ℝ) :
    Tail.near m G d (start d) = window m G d := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=R)
    (fun s => Sector.inner m d s (G s) (G d)) d
  rw [smul_eq_mul,mul_zero,mul_comm d R,← start,Tail.crop hm h.angle h.rng G] at he
  simp_rw [inner_eq m G h.angle.1,intervalIntegral.integral_const_mul] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 h.angle.1.ne')
  rw [← he,window]
  ring

end
end VortexM2.Bridge
