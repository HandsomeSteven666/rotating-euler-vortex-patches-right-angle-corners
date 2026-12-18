import VortexM2.OffsetSensitivity

open Set MeasureTheory Filter
namespace VortexM2.Offset
noncomputable section
open Sector Exchange
variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ} {F P C : ℝ → ℝ}

def size (i : Dozen.Id) :=
  ∑ j ∈ Finset.range 8, ((Dozen.data.getD i []).getD j 0).natAbs

theorem sizes : ∀ i : Fin 12, size i ≤ 810000 := by decide +kernel

theorem sum_bound (i : Dozen.Id) :
    ∑ j ∈ Finset.range 8, |coeff i j| ≤ (810000:ℝ) := by
  have he : (size i : ℝ) ≤ 810000 := by exact_mod_cast sizes i
  simpa only [size,Nat.cast_sum,Int.cast_natAbs,Int.cast_abs,coeff] using he

theorem collect_gap (i : Dozen.Id) {G H : ℕ → ℝ} (hx : 0 ≤ x)
    (h : ∀ j < 8, |G j-H j| ≤ x) :
    |collect i G-collect i H| ≤ 810000*x := by
  rw [collect,collect,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (sum_bound i) hx))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h j (Finset.mem_range.mp hj)) (abs_nonneg _)

/-- Two common scalars and two collections indexed by the eight basis functions. -/
structure Shared where
  W : ℝ
  J : ℝ
  B : ℕ → ℝ
  H : ℕ → ℝ

def Shared.column (D : Shared) (i : Dozen.Id) : RowData :=
  ⟨D.W,D.J,collect i D.B,collect i D.H⟩

def Shared.Checked (D : Shared) : Prop :=
  |mass (Margin.w 2 Scalar.old)-D.W| ≤ 1/2^33 ∧
  |mass (radial 2 Scalar.old)-D.J| ≤ 1/2^33 ∧
  (∀ j < 8, |moment (basis j) Scalar.old-D.B j| ≤ 1/2^43) ∧
  (∀ j < 8, |moment (basis j) (vertical 2 Scalar.old)-D.H j| ≤ 1/2^43)

def Checked3 (D : RowData) : Prop :=
  Close (reference 3 Solo.F Solo.ratio) D (1/2^19) (1/2^19)

theorem Shared.close {D : Shared} (h : D.Checked) (i : Dozen.Id) :
    Close (reference 2 Scalar.old (Dozen.ratio i)) (D.column i) (1/2^33) (810000*(1/2^43)) := by
  have hc : Continuous Scalar.old := clampedCandidate_continuous oldCoefficients
  refine ⟨h.1,h.2.1,?_,?_⟩
  · simp only [reference,column,collect_moment i hc]
    exact collect_gap i (by positivity) h.2.2.1
  simp only [reference,column,collect_moment i (vertical_cont 2 hc)]
  exact collect_gap i (by positivity) h.2.2.2

def fee (m : ℕ) : ℝ :=
  if m = 2 then 52*165*(1/2^33)+14*(810000*(1/2^43)) else 52*(1/2^19)+14*(1/2^19)

theorem approx_two {D : Shared} (h : D.Checked) (i : Dozen.Id) (hs : s ∈ Ioc 0 Real.pi) :
    |fixed2 i s-evaluate 2 Scalar.old (Dozen.ratio i) s (mass2 i) (D.column i)| ≤ fee 2 := by
  have he := stability Prism.two hs (ratio_cap i hs).2 (Shelf.control2.weighted_flux hs)
    (mass2 i) (Shared.close h i)
  rw [← fixed_two,mass_two]
  exact he

theorem approx_three {D : RowData} (h : Checked3 D) (hs : s ∈ Ioc 0 Real.pi) :
    |fixed3 s-evaluate 3 Solo.F Solo.ratio s mass3 D| ≤ fee 3 := by
  have he := stability Prism.three hs (rate_three.size s hs) (Shelf.control3.weighted_flux hs)
    mass3 h
  rw [mul_one] at he
  exact he

end
end VortexM2.Offset
