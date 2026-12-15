import VortexM2.MomentsConstants

open Set MeasureTheory Filter
namespace VortexM2.Moments
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
open FarQuad (rule error circle)
variable {A H : Poly} {G : ℝ → ℝ} {M c h ξ ε : ℝ} {X Z T : ℂ} {n i j : ℕ}

def model (m : ℕ) (P G : ℝ → ℝ) (H : Poly) (z : ℝ) :=
  NearQuad.evaluate P H (fixedA m G) (fixedB m G H) z

theorem change {P : ℝ → ℝ} {r s : ℝ} (hg : Frame P G M) (hz : z ∈ Flat.chart)
    (H : Poly) (a b x y : ℝ) (ha : |a-x| ≤ r) (hb : |b-y| ≤ s) :
    |NearQuad.evaluate P H a b z - NearQuad.evaluate P H x y z| ≤ r + 1/10*s := by
  have he : NearQuad.evaluate P H a b z - NearQuad.evaluate P H x y z =
      a-x + (1-(mellinQ P z)^2)*(b-y) := by
    unfold NearQuad.evaluate Density.code
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  rw [abs_mul]
  exact mul_le_mul (multiplier hg hz) hb (abs_nonneg _) (by norm_num)

theorem budget (ht : Atlas.test A = true) (hg : Frame (Hol.source A) G M)
    (hm : 2 ≤ m) (H : Poly) (hz : z ∈ Flat.chart) :
    |NearQuad.model m (Hol.source A) G H z - model m (Hol.source A) G H z| ≤ residualCap :=
  (change hg hz H _ _ _ _ (fixedA_bound ht hg hm) (fixedB_bound ht hg hm H)).trans
    (by norm_num [residualCap])

def Nodes (m : ℕ) (P G : ℝ → ℝ) (H : Poly) (ε : ℝ) :=
  ∀ j < 176, |model m P G H (Hol.param (RootGrid.node 176 j))| ≤ 75*ε

theorem nodes (ht : Atlas.test A = true) (hg : Frame (Hol.source A) G M)
    (hm : 2 ≤ m) (hε : residualCap ≤ ε) (h : Nodes m (Hol.source A) G H ε) :
    NearQuad.Nodes m (Hol.source A) G H ε := by
  intro j hj
  have he := (abs_add_le _ _).trans (add_le_add
    (budget ht hg hm H (Hol.param_mem (Hol.interior hj))) (h j hj))
  rw [sub_add_cancel] at he
  linarith only [he,hε]

end
end VortexM2.Moments
