import VortexM2.SepalTurn

open Filter Set
namespace VortexM2.Sepal
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Primitive (rad)
open Lens (root)
open BoundaryLog (width)
open Frond (pole data)

theorem from_defect (hm : m ∈ Icc 2 3) (hj : j < m) (hs : s ∈ Ioc 0 Real.pi)
    (t : ℝ) (hd : ‖defectAt (s/m) (t/s) (root m j) V‖ ≤ scale j (s/m)/2^72) :
    ‖BoundaryLog.pole (width m s) (polarUnit (Orbit.angle m j s)) (rad m t)-V‖ ≤
      1/2^70 := by
  have hp : 0 < s/m := div_pos hs.1 (by exact_mod_cast (show 0 < m by omega))
  have hn := guard hm hj hs (show 0 ≤ rad m t from (Real.exp_pos _).le)
  have hv := scale_pos j hp
  have hh := lt_of_lt_of_le (by positivity : 0 < scale j (s/m)/4) hn
  rw [cancel hs.1,norm_sub_rev] at hd
  rw [BoundaryLog.pole,div_sub' (norm_pos_iff.mp hh),norm_div,div_le_iff₀ hh]
  linarith only [hd,hn]

def raw (m j i : ℕ) (P : ℝ → ℝ) (t : ℝ) :=
  defectAt (Mask.angle t/m) (height P i t) (root m j) (pole (data m i) j (position i t))

def Test (m : ℕ) (P : ℝ → ℝ) : Prop :=
  ∀ i < 10, ∀ t ∈ Icc (knot i) (knot (i+1)), ∀ j < m,
    ‖raw m j i P t‖ ≤ scale j (Mask.angle t/m)/2^73

theorem poles (ha : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (he : Test m (Hol.source A)) : Stem.Poles m F := by
  intro i hi t ht j hj
  have hh := Mask.near (time_domain hi ht)
  have hs : Mask.angle t ∈ Ioc 0 Real.pi := ⟨hh.pos,hh.le.trans hh.domain.2⟩
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have hx : 0 < Mask.angle t/m := div_pos hs.1 (by positivity)
  have hu : Mask.angle t/m ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hp,hs.2,Real.pi_lt_four]
  have hv := expo_change hx hu (div_nonneg (hg.cap _ hs).1 hs.1.le) (height_error ha hg hi ht)
  have hd := (mul_le_of_le_one_right (norm_nonneg _)
    (pole_bound hm hi hj ht)).trans hv
  apply from_defect hm hj hs (F (Mask.angle t))
  refine (norm_le_norm_add_norm_sub' _ (raw m j i (Hol.source A) t)).trans ?_
  rw [raw,defectAt,defectAt,sub_sub_sub_cancel_right,← sub_mul,
    sub_sub_sub_cancel_right,norm_mul]
  have hf := he i hi t ht j hj
  rw [raw,defectAt] at hf
  linarith only [hf,hd,scale_ge j hx hu,hx]

end
end VortexM2.Sepal
