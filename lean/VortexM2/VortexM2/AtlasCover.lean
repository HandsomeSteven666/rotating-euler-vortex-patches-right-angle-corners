import VortexM2.AtlasIdentity

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}

theorem middle (n : ℕ) (hx : 1 ≤ x) (hy : x ≤ 6*((n:ℝ)+1)+5) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ n+1 ∧ |x-6*(i:ℝ)| ≤ 5 := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,le_rfl,?_⟩
    rw [abs_le]
    push_cast at hy ⊢
    constructor <;> linarith
  | succ n ih =>
    by_cases hl : x ≤ 6*((n:ℝ)+1)+5
    · obtain ⟨i,hi,hj,hk⟩ := ih hl
      exact ⟨i,hi,by omega,hk⟩
    refine ⟨n+2,by omega,le_rfl,?_⟩
    rw [abs_le]
    push_cast at hy ⊢
    constructor <;> linarith

theorem grid (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i ≤ 16, |96*x-(center i:ℝ)| + 1 ≤ 2*(radius i:ℝ) := by
  by_cases ha : 96*x ≤ 1
  · refine ⟨0,by decide,?_⟩
    norm_num [radius,center]
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hx.1)]
    linarith only [ha]
  by_cases hb : 95 ≤ 96*x
  · refine ⟨16,le_rfl,?_⟩
    rw [abs_of_nonpos]
    · norm_num [radius,center]
      linarith only [hb]
    · norm_num [center]
      linarith only [hx.2]
  obtain ⟨i,h0,h1,he⟩ := middle (x:=96*x) 14 (by linarith) (by norm_num;linarith)
  refine ⟨i,by omega,?_⟩
  rw [radius,if_neg (by omega),center]
  push_cast
  linarith only [he]

theorem neighborhood (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i ≤ 16, ∀ Z : ℂ, ‖Z-x‖ ≤ 1/96 → ‖coord i Z‖ ≤ 2 := by
  obtain ⟨i,hi,he⟩ := grid hx
  refine ⟨i,hi,?_⟩
  intro Z hz
  have hp : (0:ℝ) < radius i := by exact_mod_cast radius_pos i
  have hh : (96:ℂ)*Z-center i =
      96*(Z-x) + Complex.ofReal (96*x-(center i:ℝ)) := by push_cast;ring
  rw [coord,norm_div,← Complex.ofReal_intCast (radius i),Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,div_le_iff₀ hp,hh]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  linarith only [he,hz]

end
end VortexM2.Atlas
