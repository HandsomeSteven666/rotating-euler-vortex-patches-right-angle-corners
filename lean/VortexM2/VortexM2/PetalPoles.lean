import VortexM2.PetalBounds

open Filter Set
namespace VortexM2.Petal
noncomputable section
open Sector
open Stem (coeff frequency unit)
open Wall (Poly)
open Bud (angle approx scalar scalar_ok)
open Frond (Pair Represents time)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Frond (data pole)

theorem other (hm : m ∈ Icc 2 3) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1)))
    (hj : j < m) (hn : j ≠ 0) :
    ‖algebra (angle m t) (vector m i t) (Lens.root m j)
      (pole (data m i) j (position i t))‖ ≤ (7/8:ℝ)/2^75 := by
  have hx := Bud.extent hm hi ht
  have hw := anchor_close hm hj
  have hv := Sepal.pole_bound hm hi hj ht
  have hc : ‖anchor m j‖ ≤ 2 := by
    refine (norm_le_norm_add_norm_sub' _ (Lens.root m j)).trans ?_
    rw [Lens.root_norm]
    linarith only [hw]
  have hd : |angle m t-frequency i t/m| ≤ 1/2^101 := by
    have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
    rw [angle,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (m:ℝ)),abs_sub_comm]
    exact (div_le_self (abs_nonneg _) (by linarith only [hp])).trans (Stem.frequency_bound hi ht)
  rw [norm_sub_rev] at hw
  have he := change_root hx hw hv (vector m i t)
  have hg := change_angle hd (vector_bound hm hi ht) hc hv
  have hk := off hm hi ht hj hn
  have insert (u v w : ℂ) : ‖u‖ ≤ ‖w‖+‖v-w‖+‖u-v‖ := by
    exact (norm_le_norm_add_norm_sub' _ v).trans
      (add_le_add (norm_le_norm_add_norm_sub' v w) le_rfl)
  refine (insert _ (algebra (angle m t) (vector m i t) (anchor m j)
    (pole (data m i) j (position i t))) (algebra (frequency i t/m)
    (vector m i t) (anchor m j) (pole (data m i) j (position i t)))).trans ?_
  linarith only [he,hg,hk]

theorem relation (hm : m ∈ Icc 2 3) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1)))
    (hj : j < m) :
    ‖algebra (angle m t) (vector m i t) (Lens.root m j)
      (pole (data m i) j (position i t))‖ ≤ Sepal.scale j (angle m t)*(7/8)/2^75 := by
  unfold Sepal.scale
  split
  · subst j
    linarith only [main hm hi ht,(Bud.extent hm hi ht).1]
  · rename_i hn
    simpa only [one_mul] using other hm hi ht hj hn

theorem poles (hm : m ∈ Icc 2 3) : Bud.Test m := by
  intro i hi t ht j hj
  have hx := Bud.extent hm hi ht
  have hv := Sepal.pole_bound hm hi hj ht
  have he := (mul_le_of_le_one_right (norm_nonneg _) hv).trans (complete hm hi ht)
  refine (norm_le_norm_add_norm_sub' _ (algebra (angle m t) (vector m i t)
    (Lens.root m j) (pole (data m i) j (position i t)))).trans ?_
  have equal (x y : ℝ) (U W V : ℂ) :
      Sepal.defectAt x y W V-algebra x U W V =
        (Sepal.expo x y-(1+(x:ℂ)*U))*V := by
    rw [Sepal.defectAt,algebra]
    push_cast
    ring
  rw [equal,norm_mul]
  rw [model] at he
  linarith only [he,relation hm hi ht hj,Sepal.scale_ge j hx.1 hx.2]

theorem all (hm : m ∈ Icc 2 3) : Sepal.Test m (Sepal.source m) :=
  Bud.transfer hm (poles hm)

end
end VortexM2.Petal
