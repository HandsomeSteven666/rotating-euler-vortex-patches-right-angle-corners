import VortexM2.MomentsTotal

open Set MeasureTheory Filter
namespace VortexM2.Moments
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
open FarQuad (rule error circle)
variable {A H : Poly} {G : ℝ → ℝ} {M c h ξ ε : ℝ} {X Z T : ℂ} {n i j : ℕ}

def fixedA (m : ℕ) (G : ℝ → ℝ) := Tail.rate m * total (area m G)

def fixedB (m : ℕ) (G : ℝ → ℝ) (H : Poly) :=
  total (edge m G) + Real.log Tail.cut - Real.log R - 1 + Real.log 2 -
    Real.log Real.pi - Density.endpoint H (centerZ Tail.cut)

theorem fixedA_bound (ht : Atlas.test A = true) (hg : Frame (Hol.source A) G M)
    (hm : 2 ≤ m) : |Density.constA m G - fixedA m G| ≤ 2/10^13 := by
  have he := total_error (test_area ht hg hm)
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hv : 0 < (m:ℝ) := by linarith only [hp]
  have hr : |Tail.rate m| ≤ 1 := by
    rw [Tail.rate,abs_of_pos (by positivity),div_le_iff₀ hv,one_mul]
    exact hp
  rw [Density.constA,fixedA,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans he

theorem fixedB_bound (ht : Atlas.test A = true) (hg : Frame (Hol.source A) G M)
    (hm : 2 ≤ m) (H : Poly) : |Density.constEdge m G H - fixedB m G H| ≤ 2/10^13 := by
  have he := total_error (test_edge ht hg hm)
  rw [Density.constEdge,fixedB,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
    add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
    add_sub_add_right_eq_sub]
  exact he

theorem multiplier {P : ℝ → ℝ} (hg : Frame P G M) (hz : z ∈ Flat.chart) :
    |1-(mellinQ P z)^2| ≤ 1/10 := by
  have hp := hg.bound z ⟨hz.1.le,hz.2.trans (by norm_num)⟩
  have hs : |z*P z| ≤ 1/40 := by
    rw [abs_mul,abs_of_pos hz.1]
    exact (mul_le_mul hz.2 hp (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hq : |2-z*P z| ≤ 3 := (abs_sub _ _).trans
    ((add_le_add le_rfl hs).trans (by norm_num))
  rw [mellinQ,show 1-(1-z*P z)^2 = z*P z*(2-z*P z) by ring,abs_mul]
  exact (mul_le_mul hs hq (abs_nonneg _) (by norm_num)).trans (by norm_num)

end
end VortexM2.Moments
