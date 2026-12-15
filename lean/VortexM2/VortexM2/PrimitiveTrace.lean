import VortexM2.PrimitivePhysical
import VortexM2.PrimitiveEuclidean
import VortexM2.FlatTrace

open Set MeasureTheory Filter
namespace VortexM2.Primitive
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

def area (m : ℕ) (G : ℝ → ℝ) (r : ℝ) := ∫ s in r..Real.pi, fluxCol m s (G s)

theorem area_eq (hm : 1 ≤ m) (hr : r ∈ Ioc 0 Real.pi) (G : ℝ → ℝ) :
    Tail.momentA m G r = area m G r := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hr.2] at hs
  have hp := hr.1.trans_le hs.1
  exact flux_col hm (lt_of_le_of_ne (Real.cos_le_one s)
    (fun he => hp.ne' ((Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith only [Real.pi_pos,hp] : -(2*Real.pi) < s)
      (by linarith only [Real.pi_pos,hs.2] : s < 2*Real.pi)).mp he))) _

def model (m : ℕ) (P G : ℝ → ℝ) (z : ℝ) :=
  localValue P z + (Tail.rate m * area m G Tail.cut + Bridge.polynomial P z +
    (1-(mellinQ P z)^2)*Bridge.codeB m P G z)

theorem model_eq (hm : 1 ≤ m) (P G : ℝ → ℝ) (z : ℝ) :
    Flat.model m P G z = model m P G z := by
  rw [Flat.model,Bridge.scalar,special_eq,area_eq hm Bridge.cp,model]

def Bands (m : ℕ) (G : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ i : Fin 7, ∀ u ∈ Icc (1:ℝ) 2,
    let L := (2:ℝ)^i.val*u
    |total m G (Limit.angle L)| ≤ ε * (4*Real.pi*L)

def Check (m : ℕ) (P G : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ z ∈ Flat.chart, |z * model m P G z| ≤ 12*ε

def Trace (m : ℕ) (P G : ℝ → ℝ) (ε : ℝ) : Prop := Bands m G ε ∧ Check m P G ε

theorem bands_iff (hm : m = 2 ∨ m = 3) (G : ℝ → ℝ) (ε : ℝ) :
    Limit.Trace 7 m G ε ↔ Bands m G ε := by
  unfold Limit.Trace Bands
  refine forall_congr' fun i => forall_congr' fun u => forall_congr' fun hu => ?_
  dsimp only
  rw [total_eq hm (Limit.angle_phase (Limit.angle_ge i.val hu))]

theorem trace_iff (hm : m = 2 ∨ m = 3) (P G : ℝ → ℝ) (ε : ℝ) :
    Flat.Trace m P G ε ↔ Trace m P G ε := by
  simp only [Flat.Trace,Trace,Flat.Check,Check,bands_iff hm,model_eq (by omega : 1 ≤ m)]

end
end VortexM2.Primitive
