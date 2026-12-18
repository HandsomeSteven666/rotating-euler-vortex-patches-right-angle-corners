import VortexM2.AspenCoordinate

open Filter Set
namespace VortexM2.Aspen
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Stem (code rate poly evaluated coeff frequency unit)
open Bud (scalar scalar_ok)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Grove (angle)

structure Profile (m : ℕ) (F : ℝ → ℝ) (M : ℝ) : Prop where
  order : m ∈ Icc 2 3
  graph : Maple.Graph m (Sepal.source m) F M
  near : Pollen.Profile m F

theorem two : Profile 2 initialNewtonProfile (5*Real.pi) := by
  have he : Sepal.source 2 = Bridge.P2 := by
    change Hol.source Density.a2 = _
    rw [Hol.source,Density.original2]
  exact ⟨Pollen.profile2.order,by rw [he];exact Maple.graph2,Pollen.profile2⟩

theorem three : Profile 3 Solo.F (2*Real.pi) := by
  have he : Sepal.source 3 = Bridge.P3 := by
    change Hol.source Density.a3 = _
    rw [Hol.source,Density.original3]
  exact ⟨Pollen.profile3.order,by rw [he];exact Maple.graph3,Pollen.profile3⟩

theorem q_move (m : ℕ) (ht : tail t) :
    |mellinQ (Sepal.source m) (1/den (coord t))-
      mellinQ (Sepal.source m) (centerZ (angle t))| ≤ 1/2^126 := by
  have ha : Atlas.test (Bud.raw m) = true := by
    rw [Bud.raw]
    split
    · exact Atlas.test2
    · exact Atlas.test3
  have he : ‖(↑(1/den (coord t):ℝ):ℂ)-centerZ (angle t)‖ ≤ 1/2^128 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact z_error ht
  have hv := (Atlas.control ha _ (Bridge.zmem (phase_mem ht)) _ (he.trans (by norm_num))).2
  rw [Disk.q_real,Disk.q_real,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at hv
  rw [← Bud.raw_source]
  exact hv.trans ((mul_le_mul_of_nonneg_left he (by norm_num)).trans (by norm_num))

theorem ratio (hp : Profile m F M) (ht : tail t) :
    |value (height m) (coord t)-F (angle t)/angle t| ≤ 1/2^87 := by
  have hs := phase_mem ht
  have hg := hp.graph.frame
  have hf : F (angle t)/angle t =
      (1-Real.exp (-t)/2)*mellinQ (Sepal.source m) (centerZ (angle t)) := by
    rw [hg.graph _ hs,centerA,mul_assoc,mul_div_cancel_left₀ _ hs.1.ne',angle]
    field_simp [Real.pi_ne_zero]
    ring
  refine (abs_sub_le _ _ _).trans ((add_le_add (height_close hp.order (coord_mem ht))
    ((abs_sub_le _ _ _).trans (add_le_add (q_move m ht) le_rfl))).trans ?_)
  rw [hf,show ∀ a b : ℝ, b-(1-a)*b=a*b by intros;ring,abs_mul,abs_of_pos (by positivity :
    0 < Real.exp (-t)/2)]
  have hh := mul_le_mul (div_le_div_of_nonneg_right (tiny ht) two_pos.le)
    (hg.q (Bridge.zmem hs)) (abs_nonneg _) (by norm_num)
  linarith only [hh]

theorem slope (hm : m ∈ Icc 2 3) (ht : tail t) :
    |value (gradient m) (coord t)-Maple.slope (Sepal.source m) (angle t)| ≤ 1/2^87 := by
  have hz := Bridge.zmem (phase_mem ht)
  have hm' := inside (coord_mem ht)
  have he := (Birch.lipschitz (Birch.valid m) hm' hz).trans
    (mul_le_mul_of_nonneg_left (z_error ht) (by norm_num))
  have hh := Birch.size_kernel (Birch.valid m) hz
  rw [Bud.raw_source] at he hh
  refine (abs_sub_le _ _ _).trans ((add_le_add (gradient_close hm (coord_mem ht))
    ((abs_sub_le _ _ _).trans (add_le_add he le_rfl))).trans ?_)
  rw [Birch.slope_eq,show angle t/Real.pi = Real.exp (-t) by
      rw [angle,mul_div_cancel_left₀ _ Real.pi_ne_zero],
    show ∀ a b : ℝ, b-(1-a)*b=a*b by intros;ring,abs_mul,abs_of_pos (Real.exp_pos _)]
  linarith only [mul_le_mul (tiny ht) hh (abs_nonneg _) (by norm_num)]

end
end VortexM2.Aspen
