import VortexM2.HolTrace

open Set MeasureTheory Filter
namespace VortexM2.FarQuad
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ}

def Band (h : ℝ) := 8 ≤ h ∧ 2*h ≤ R
def circle (T : ℂ) := ‖T-(3:ℂ)/2‖ ≤ 5/8

theorem Band.pos (hh : Band h) : 0 < h := by linarith only [hh.1]

theorem real_circle (ht : t ∈ Icc (1:ℝ) 2) : circle t := by
  have he : (3:ℂ)/2 = Complex.ofReal (3/2) := by norm_num
  rw [circle,he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [ht.1,ht.2]

theorem barrel (ht : T ∈ unitAnnulus) : circle ((3+(T+T⁻¹)/2)/2) := by
  obtain ⟨ha,hb⟩ := Disk.radii ht
  have he := panelJoukowski_distance_exact_scale (by norm_num : (0:ℝ) ≤ 1/2) (m:=3/2) ha hb
  rw [dist_eq_norm,panelJoukowski] at he
  push_cast at he
  rw [circle,show (3+(T+T⁻¹)/2)/2 = 3/2+1/2*(T+T⁻¹)/2 by ring]
  exact he.trans (by norm_num)

theorem circle.real (ht : circle T) : 7/8 ≤ T.re := by
  have he := (Complex.abs_re_le_norm _).trans ht
  rw [Complex.sub_re,Complex.div_ofNat_re,abs_le] at he
  norm_num at he
  linarith only [he.1]

theorem circle.bounds (ht : circle T) : 7/8 ≤ ‖T‖ ∧ ‖T‖ ≤ 17/8 := by
  refine ⟨ht.real.trans (Complex.re_le_norm _),?_⟩
  have he := norm_add_le (T-3/2) (3/2)
  rw [sub_add_cancel,norm_div,Complex.norm_ofNat,Complex.norm_ofNat] at he
  unfold circle at ht
  linarith only [he,ht]

theorem circle.slit (ht : circle T) : T ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl ((by norm_num : (0:ℝ) < 7/8).trans_le ht.real))

theorem scale (hh : Band h) (ht : circle T) :
    7 ≤ ‖(h:ℂ)*T‖ ∧ ‖(h:ℂ)*T‖ ≤ 2*R := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh.pos]
  constructor
  · exact le_trans (by norm_num : (7:ℝ) ≤ 8*(7/8))
      (mul_le_mul hh.1 ht.bounds.1 (by norm_num) hh.pos.le)
  exact (mul_le_mul_of_nonneg_left ht.bounds.2 hh.pos.le).trans
    ((mul_le_mul_of_nonneg_left (by norm_num : (17:ℝ)/8 ≤ 4) hh.pos.le).trans
      ((show h*4=2*(2*h) by ring).trans_le (mul_le_mul_of_nonneg_left hh.2 two_pos.le)))

end
end VortexM2.FarQuad
