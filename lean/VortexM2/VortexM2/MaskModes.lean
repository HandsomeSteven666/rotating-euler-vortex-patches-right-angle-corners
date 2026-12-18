import VortexM2.MaskCauchy

open Set MeasureTheory Filter
namespace VortexM2.Mask
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog
open Sap (knot)

theorem Near.rescale (hh : Near s h) (hm : m ∈ Icc 2 3) (hj : j ≤ 30) (F : ℝ → ℝ) :
    |modes m F s s j - modes m F h s j| ≤ 1/2^96 := by
  rw [Relay.scale_modes hh.domain.1 h,← one_sub_mul,abs_mul,abs_of_nonneg (hh.power j).1]
  have hc := modes_le (le_trans (by decide) hm.1) hh.domain hh.domain.1 le_rfl F j
  have he : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  have hv : (j:ℝ) ≤ 30 := by exact_mod_cast hj
  exact (mul_le_mul (hh.power j).2 (hc.trans he) (abs_nonneg _) (by positivity)).trans
    (by linarith only [hv])

theorem Near.move (hh : Near s h) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3) (hj : j ≤ 30) :
    |modes m F h s j - modes m F h h j| ≤ 1/2^96 := by
  have he := hh.variation (f:=groupMode A m h j)
    (fun _ hz => groupMode_bound ht hg hz hm hh.pos hh.le hj)
  have hv := (Complex.abs_re_le_norm _).trans he
  rwa [Complex.sub_re,groupMode_real hg hh.domain,groupMode_real hg
    ⟨hh.pos,hh.le.trans hh.domain.2⟩] at hv

def force (m : ℕ) (F : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  modes m F (angle t) (angle t) (n+1)

theorem change (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hn : n < 10) (hs : t ∈ Icc (0:ℝ) 128) :
    |Grove.force m F n t - force m F n t| ≤ 1/2^95 := by
  have hh := near hs
  have hj : n+1 ≤ 30 := by omega
  exact (abs_sub_le _ _ _).trans ((add_le_add (hh.rescale hm hj F)
    (hh.move ht hg hm hj)).trans (by norm_num))

def Test (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ i < 10, ∀ t ∈ Icc (knot i) (knot (i+1)), ∀ n < 10,
    |force m F n t-Grove.lhs m n i t| ≤ Grove.tol n-1/2^95

theorem transfer (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (he : Test m F) : Grove.Test m F := by
  intro i hi t hs n hn
  have hu : t ∈ Icc (0:ℝ) 128 := by
    have hl := (Sap.knot_mono.monotone (Nat.zero_le i)).trans hs.1
    have hr := hs.2.trans (Sap.knot_mono.monotone (show i+1 ≤ 10 by omega))
    norm_num [knot] at hl hr
    exact ⟨hl,hr⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add (change ht hg hm hn hu)
    (he i hi t hs n hn)).trans_eq (by ring))

end
end VortexM2.Mask
