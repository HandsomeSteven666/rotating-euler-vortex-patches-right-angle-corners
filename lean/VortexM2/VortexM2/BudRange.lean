import VortexM2.BudHeight

open Filter Set
namespace VortexM2.Bud
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def sizes (m i : ℕ) :=
  let w := word m i
  decide (Density.mass (lift w).tail ≤ (lift w).headD 0) &&
  decide (Density.mass (lift w) ≤ 2*unit) &&
  (decide (i = 0) || decide (first w = finish (word m (i-1))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem all : [2,3].all (fun m => (List.range 10).all (sizes m)) = true := by decide +kernel

theorem sized (hm : m ∈ Icc 2 3) (hi : i < 10) : sizes m i = true := by
  have hh : m ∈ [2,3] := by obtain ⟨_,_⟩ := hm; simp; omega
  exact List.all_eq_true.mp (List.all_eq_true.mp all m hh) i (List.mem_range.mpr hi)

theorem range (hm : m ∈ Icc 2 3) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    approx m i t ∈ Icc (0:ℝ) 2 := by
  have hv := sized hm hi
  simp only [sizes,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hp : (Density.mass (lift (word m i)):ℝ) ≤ 2*2^120 := by
    exact_mod_cast (show Density.mass (lift (word m i)) ≤ 2*2^120 from hv.1.2)
  have hx := Frond.position_mem ht
  rw [approx,evaluated,poly]
  exact ⟨div_nonneg (Sepal.positive hv.1.1 hx) (by norm_num),
    (div_le_iff₀ (by norm_num : (0:ℝ) < 2^120)).mpr
      ((le_abs_self _).trans ((Sepal.bound _ _ hx).trans hp))⟩

theorem joint (hm : m ∈ Icc 2 3) (hi : i+1 < 10) :
    approx m (i+1) (knot (i+1)) = approx m i (knot (i+1)) := by
  have hv := sized hm hi
  simp only [sizes,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.succ_ne_zero,
    false_or,Nat.add_sub_cancel] at hv
  rw [approx,approx,Stem.left,Stem.right,hv.2]

def angle (m : ℕ) (t : ℝ) := Grove.angle t/m

theorem extent (hm : m ∈ Icc 2 3) (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    angle m t ∈ Ioc (0:ℝ) 2 := by
  have hh := Mask.near (Sepal.time_domain hi ht)
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  refine ⟨div_pos hh.domain.1 (by positivity),?_⟩
  rw [angle,div_le_iff₀ (by positivity)]
  linarith only [hp,hh.domain.2,Real.pi_lt_four]

end
end VortexM2.Bud
