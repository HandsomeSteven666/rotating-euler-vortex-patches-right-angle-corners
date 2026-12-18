import VortexM2.PetalModels

open Filter Set
namespace VortexM2.Pollen
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (angle approx)
open BoundaryLog (unitStep width target)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Sepal (time_domain zeta base height)

theorem coordinates (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |zeta i t-centerZ (Grove.angle t)| ≤ 1/2^85 := by
  have hv := time_domain hi ht
  have hn : (i:ℝ) ≤ 10 := by exact_mod_cast hi.le
  have hh := abs_le.mp (Sepal.total hi ht)
  rw [Sepal.realZ] at hh
  rw [zeta,abs_le]
  constructor <;> linarith only [hh.1,hh.2,hv.2,hn]

theorem shape (ha : Atlas.test A = true) (hi : i < 10)
    (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |mellinQ (Hol.source A) (zeta i t)-mellinQ (Hol.source A) (centerZ (Grove.angle t))| ≤
      1/2^83 := by
  have hu := Bridge.zmem (Mask.near (time_domain hi ht)).domain
  have hh : ‖(zeta i t:ℂ)-centerZ (Grove.angle t)‖ ≤ 1/2^85 := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact coordinates hi ht
  have hq := (Atlas.control ha _ hu _ (hh.trans (by norm_num))).2
  rw [Disk.q_real,Disk.q_real,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hq
  exact hq.trans ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans (by norm_num))

theorem ratio (ha : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |height (Hol.source A) i t-F (Grove.angle t)/Grove.angle t| ≤ 1/2^82 := by
  have he := Mask.near (time_domain hi ht)
  have hs := he.domain
  have hb : |1-Grove.angle t/(2*Real.pi)| ≤ 1 := by
    have hp : Grove.angle t/(2*Real.pi) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith only [hs.2,Real.pi_pos])
    rw [abs_of_nonneg (sub_nonneg.mpr hp)]
    exact sub_le_self _ (div_nonneg hs.1.le (by positivity))
  have hl : |base i t-(1-Grove.angle t/(2*Real.pi))| ≤ 1/2^98 := by
    refine (abs_sub_le _ (1-Mask.angle t/(2*Real.pi)) _).trans
      ((add_le_add_right (Sepal.base_close hi ht) _).trans ?_)
    rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi),
      abs_of_nonneg (sub_nonneg.mpr he.le)]
    have hh := div_le_self (sub_nonneg.mpr he.le)
      (by linarith only [Real.pi_gt_three] : 1 ≤ 2*Real.pi)
    linarith only [hh,he.gap,hs.2,Real.pi_lt_four]
  rw [Sepal.height,hg.graph _ hs,centerA,mul_assoc,mul_div_cancel_left₀ _ hs.1.ne',
    show ∀ b c x y : ℝ, b*x-c*y = (b-c)*x+c*(x-y) by intros;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hl (hg.q (Sepal.zeta_mem hi ht))
    (abs_nonneg _) (by norm_num)) (mul_le_mul hb (shape ha hi ht)
    (abs_nonneg _) zero_le_one)).trans (by norm_num)

structure Profile (m : ℕ) (F : ℝ → ℝ) : Prop where
  order : m ∈ Icc 2 3
  close : ∀ i < 10, ∀ t ∈ Icc (knot i) (knot (i+1)),
    |approx m i t-F (Grove.angle t)/Grove.angle t| ≤ 1/2^79

theorem profile (ha : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hp : Hol.source A = Sepal.source m) : Profile m F := by
  refine ⟨hm,fun i hi t ht => ?_⟩
  have hh := ratio ha hg hi ht
  rw [hp] at hh
  exact (abs_sub_le _ _ _).trans ((add_le_add (Bud.height hm hi ht) hh).trans (by norm_num))

theorem profile2 : Profile 2 initialNewtonProfile := by
  have he : Hol.source Density.a2 = Bridge.P2 := by rw [Hol.source,Density.original2]
  exact profile (M:=5*Real.pi) Atlas.test2 (by rw [he];exact Bridge.frame2)
    ⟨le_rfl,by decide⟩ rfl

theorem profile3 : Profile 3 Solo.F := by
  have he : Hol.source Density.a3 = Bridge.P3 := by rw [Hol.source,Density.original3]
  exact profile (M:=2*Real.pi) Atlas.test3 (by rw [he];exact Bridge.frame3)
    ⟨by decide,le_rfl⟩ rfl

end
end VortexM2.Pollen
