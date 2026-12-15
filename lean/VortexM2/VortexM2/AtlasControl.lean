import VortexM2.AtlasCover

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}

theorem base_r (A : Poly) : (0:ℝ) < base A := by exact_mod_cast base_pos A

theorem norm_base (A : Poly) : ‖96*(base A:ℂ)‖ = 96*(base A:ℝ) := by
  rw [norm_mul,Complex.norm_ofNat,← Complex.ofReal_intCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (base_r A)]

theorem coord_bound (ht : test A = true) (hi : i ≤ 16) (hz : ‖coord i Z‖ ≤ 2) :
    ‖Disk.q A Z‖ ≤ 2 := by
  have he := Disk.value_le (vector A i) hz
  rw [vector_complex,norm_mul,norm_base] at he
  have hb : (Disk.weight (vector A i):ℝ) ≤ 192*(base A:ℝ) := by exact_mod_cast (sound ht hi).1
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<96) (base_r A))
  linarith only [he,hb]

theorem coord_lip (ht : test A = true) (hi : i ≤ 16) (hz : ‖coord i Z‖ ≤ 2)
    (hx : ‖coord i X‖ ≤ 2) : ‖Disk.q A Z-Disk.q A X‖ ≤ 4*‖Z-X‖ := by
  have hr : (0:ℝ) < radius i := by exact_mod_cast radius_pos i
  have he := Disk.value_diff (vector A i) hz hx
  have hb : (Disk.slope (vector A i):ℝ) ≤ 4*(radius i:ℝ)*(base A:ℝ) := by
    exact_mod_cast (sound ht hi).2
  have hh := he.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [vector_complex,vector_complex,← mul_sub,norm_mul,norm_base,coord,coord,← sub_div,
    sub_sub_sub_cancel_right,← mul_sub,norm_div,norm_mul,Complex.norm_ofNat,
    ← Complex.ofReal_intCast (radius i),Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hh
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<96) (base_r A))
  exact hh.trans_eq (by field_simp;ring)

def Control (A : Poly) : Prop := ∀ x ∈ Icc (0:ℝ) 1, ∀ Z : ℂ, ‖Z-x‖ ≤ 1/96 →
  ‖Disk.q A Z‖ ≤ 2 ∧ ‖Disk.q A Z-Disk.q A x‖ ≤ 4*‖Z-x‖

theorem control (ht : test A = true) : Control A := by
  intro x hx Z hz
  obtain ⟨i,hi,he⟩ := neighborhood hx
  exact ⟨coord_bound ht hi (he _ hz),coord_lip ht hi (he _ hz) (he _ (by norm_num))⟩

theorem two : Control Density.a2 := control test2
theorem three : Control Density.a3 := control test3

end
end VortexM2.Atlas
