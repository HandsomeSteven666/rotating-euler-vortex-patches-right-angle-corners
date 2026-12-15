import VortexM2.PlaneFitLocation
import VortexM2.PlaneFitPlane

open Set MeasureTheory Filter
namespace VortexM2.PlaneFit
noncomputable section
open LogFit
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Window (gap gi)
open Bridge (R rp big Frame shift P2 P3)
open Primitive (logAnti moved plane)
variable {q h w f g l : ℝ} {c : Block} {i : Fin 32} {j k : ℕ}
variable {P G : ℝ → ℝ} {Y : ℝ}
variable {Q : ℕ → ℝ}

def value (P : ℝ → ℝ) (n : ℕ) := mellinQ P ((n:ℝ) / Fine.scale)

def Accurate (P : ℝ → ℝ) (Q : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, (n:ℝ) / Fine.scale ∈ Ioc (0:ℝ) (1/80) →
    Q n ∈ Icc (0:ℝ) 2 ∧ |value P n - Q n| ≤ 1/2^225

theorem exact_value (hg : Frame P G Y) : Accurate P (value P) := by
  intro n hn
  exact ⟨Flat.q_bound hg hn, by rw [sub_self,abs_zero]; positivity⟩

theorem fits (hg : Frame P G Y) (hl : Flat.Lip P) (hq : Accurate P Q)
    (hj : j < 176) (hk : k < count c) (i : Fin 32) :
    Pair (mellinQ P (zeta j)) (point c k i) (Flat.profile P (zeta j) (point c k i))
      (Q (Fine.zi j)) (site c k i) (Q (input j c k i)) := by
  have h₁ := zeta_mem hj
  have h₂ := param_mem hj
  have ht : (1:ℝ)/127 ≤ 1/80 := by norm_num
  have hp := hq (Fine.zi j) ⟨h₂.1,h₂.2.trans ht⟩
  have hh := hq _ (sample_mem hj hk i)
  have hv := (safe h₁ ((log_top hk i).trans (by norm_num))).2
  refine ⟨⟨Flat.q_bound hg ⟨h₁.1,h₁.2.trans ht⟩, physical hk i, Flat.q_bound hg hv⟩,
    ⟨hp.1,site_mem hk i,hh.1⟩,?_,nearby hk i,?_⟩
  · exact (abs_sub_le _ (value P (Fine.zi j)) _).trans
      ((add_le_add (center_error hg hl hj) hp.2).trans (by norm_num))
  · exact (abs_sub_le _ (value P (input j c k i)) _).trans
      ((add_le_add (profile_error hg hl hj hk i) hh.2).trans (by norm_num))

end
end VortexM2.PlaneFit
