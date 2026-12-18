import VortexM2.AspenCover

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
open Sap (time)

def vectorAt (m i : ℕ) (t : ℝ) :=
  if i < 10 then Petal.vector m i t else linear (value (height m) (coord t))

def slopeAt (m i : ℕ) (t : ℝ) :=
  if i < 10 then Birch.approx m i t else value (gradient m) (coord t)

def angleAt (i : ℕ) (t : ℝ) := if i < 10 then frequency i t else (0:ℝ)

structure Accurate (m : ℕ) (F : ℝ → ℝ) (i : ℕ) (s : ℝ) : Prop where
  loc : window i (time s)
  angle : |angleAt i (time s)-s| ≤ 1/2^101
  vector : ‖Maple.vector m F s-vectorAt m i (time s)‖ ≤ 1/2^77
  slope : |slopeAt m i (time s)-Maple.slope (Sepal.source m) s| ≤ 1/2^79

theorem accurate (hp : Profile m F M) (hs : 0 < s) (hi : window i (time s)) :
    Accurate m F i s := by
  have he := Grove.recover hs
  refine ⟨hi,?_,?_,?_⟩
  · rcases hi with ⟨hi,ht⟩|⟨rfl,ht⟩
    · rw [angleAt,if_pos hi]
      simpa only [he] using Stem.frequency_bound hi ht
    · rw [angleAt,if_neg (by decide : ¬10 < 10),zero_sub,abs_neg,abs_of_pos hs,← he,angle]
      exact (mul_le_mul Real.pi_lt_four.le (tiny ht) (Real.exp_pos _).le
        (by norm_num)).trans (by norm_num)
  · rcases hi with ⟨hi,ht⟩|⟨rfl,ht⟩
    · rw [vectorAt,if_pos hi]
      simpa only [he] using Maple.accurate hp.near hi ht
    · rw [vectorAt,if_neg (by decide : ¬10 < 10)]
      have hh := vector hp ht
      rw [he] at hh
      exact hh.trans (by norm_num)
  · rcases hi with ⟨hi,ht⟩|⟨rfl,ht⟩
    · rw [slopeAt,if_pos hi]
      simpa only [he] using Birch.uniform hp.order hi ht
    · rw [slopeAt,if_neg (by decide : ¬10 < 10)]
      have hh := slope hp.order ht
      rw [he] at hh
      exact hh.trans (by norm_num)

def All (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ i < 10, ∀ y ∈ Icc (-1:ℝ) 1,
    let d := Limit.angle (place i y)
    (∃ j < 10, Accurate m F j d) ∧
    (∀ x ∈ Icc Clover.floor (Clover.ceiling d), ∃ k ≤ 10, Accurate m F k (d*x))

theorem all_inputs (hp : Profile m F M) : All m F := by
  intro i hi y hy
  have hd := Limit.angle_phase (PanelTrace.locate_mem Graded.windows hi hy).1
  have hx : (1:ℝ) ∈ Icc Clover.floor (Clover.ceiling (Limit.angle (place i y))) :=
    ⟨Clover.floor_le,Clover.height hd⟩
  obtain ⟨j,hj,hw⟩ := (points hi hy hx).1
  refine ⟨⟨j,hj,accurate hp hd.1 hw⟩,fun x hx => ?_⟩
  obtain ⟨k,hk⟩ := (points hi hy hx).2
  have hl : k ≤ 10 := hk.elim (fun h => h.1.le) (fun h => h.1.le)
  exact ⟨k,hl,accurate hp (Clover.within hd hx).1 hk⟩

theorem all2 : All 2 initialNewtonProfile := all_inputs two
theorem all3 : All 3 Solo.F := all_inputs three

end
end VortexM2.Aspen
