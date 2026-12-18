import VortexM2.PollenReplace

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

open Graded (place table)
open Grove (span motion)
variable {α : ℤ}

def base (m i j : ℕ) (α : ℤ) (x : ℝ) :=
  table m i x + gain (estimate m j (place i x-1)) (target m α)

def total (m i j k : ℕ) (α : ℤ) (x : ℝ) :=
  base m i j α x + tail m j k (place i x)

def budget (c L : ℝ) := c*L-1/2^47

theorem base_error (hp : Profile m F) (ha : |target m α| ≤ 8) (hj : j < 10)
    (ht : place i x-1 ∈ Icc (knot j) (knot (j+1))) :
    |Grove.common m F α i x-base m i j α x| ≤ 1/2^62 := by
  have he := gain_change (unit_motion hp hj ht)
    ((unit_estimate hp.order hj ht).trans (by norm_num)) (motion_gap hp hj ht) ha
  rw [Grove.common,base,add_sub_add_left_eq_sub]
  rw [gain,Complex.neg_im,neg_sq] at he
  exact he

theorem total_error (hp : Profile m F) (ha : |target m α| ≤ 8) (hj : j < 10)
    (ht : place i x-1 ∈ Icc (knot j) (knot (j+1))) (hk : k < 10)
    (hs : span (place i x) ∈ Icc (knot k) (knot (k+1))) :
    |Grove.joined m F α i k x-total m i j k α x| ≤ 1/2^47 := by
  unfold Grove.joined total
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (base_error hp ha hj ht)
    (tail_error hp hj ht hk hs)).trans (by norm_num))

structure Fit (m : ℕ) (α : ℤ) (c : ℝ) : Prop where
  early : ∀ i < 3, ∀ x ∈ Icc (-1:ℝ) 1, ∃ j < 10,
    place i x-1 ∈ Icc (knot j) (knot (j+1)) ∧ |base m i j α x| ≤ budget c (place i x)
  late : ∀ i ∈ Ico 3 10, ∀ k ∈ Icc (Grove.range i).1 (Grove.range i).2, ∀ x ∈ Icc (-1:ℝ) 1,
    span (place i x) ∈ Icc (knot k) (knot (k+1)) → ∃ j < 10,
    place i x-1 ∈ Icc (knot j) (knot (j+1)) ∧ |total m i j k α x| ≤ budget c (place i x)

theorem pass (he : |a-b| ≤ 1/2^47) (hb : |b| ≤ budget c L) : |a| ≤ c*L := by
  have hh := abs_sub_le a b 0
  rw [sub_zero,sub_zero] at hh
  rw [budget] at hb
  linarith only [he,hb,hh]

theorem Fit.transfer (hf : Fit m α c) (hp : Profile m F) (ha : |target m α| ≤ 8) :
    Grove.Fit m F α c := by
  constructor
  · intro i hi x hx
    obtain ⟨j,hj,hs,he⟩ := hf.early i hi x hx
    exact pass ((base_error hp ha hj hs).trans (by norm_num)) he
  · intro i hi k hk x hx hs
    obtain ⟨j,hj,ht,he⟩ := hf.late i hi k hk x hx hs
    have hu : k < 10 := by
      have hn := hk.2
      unfold Grove.range at hn
      split at hn <;> exact lt_of_le_of_lt hn (by decide)
    exact pass (total_error hp ha hj ht hu hs) he

end
end VortexM2.Pollen
