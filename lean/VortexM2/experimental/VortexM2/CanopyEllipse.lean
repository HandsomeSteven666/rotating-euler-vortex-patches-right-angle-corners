import VortexM2.CanopyReal

open Set MeasureTheory Filter
namespace VortexM2.Canopy
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Bridge
variable {T D : ℂ} {p q : ℝ}

open PanelTrace

theorem ellipse (hw : Z ∈ unitAnnulus) :
    71 ≤ (panelJoukowski 103 25 Z).re := by
  have hr := Disk.radii hw
  have hp : 0 < ‖Z‖ := by linarith only [hr.1]
  have h1 : ‖Z‖ + ‖Z‖⁻¹ ≤ 5/2 := by
    rw [← le_sub_iff_add_le',← one_div,div_le_iff₀ hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2)]
  have h2 : ‖Z+Z⁻¹‖ ≤ 5/2 := (norm_add_le _ _).trans (by rw [norm_inv]; exact h1)
  have h3 : ‖panelJoukowski 103 25 Z-(103:ℝ)‖ ≤ 25*(5/2)/2 := by
    rw [panelJoukowski,add_sub_cancel_left,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 25),Complex.norm_ofNat]
    gcongr
  have hv := (abs_le.mp ((Complex.abs_re_le_norm _).trans h3)).1
  rw [Complex.sub_re,Complex.ofReal_re] at hv
  linarith only [hv]

def parameter (L : ℝ) := (L-103)/25

theorem inside (hl : L ∈ Icc (78:ℝ) 128) : parameter L ∈ Icc (-1:ℝ) 1 := by
  rw [parameter,mem_Icc]
  constructor <;> linarith only [hl.1,hl.2]

theorem invert (L : ℝ) : locate 78 50 (parameter L) = L := by
  rw [locate,parameter]
  ring

end
end VortexM2.Canopy
