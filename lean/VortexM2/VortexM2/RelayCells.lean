import VortexM2.BoundaryLogModePair

open Set MeasureTheory Filter
namespace VortexM2.Relay
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}

open Moments (mid)

def Room (h b : ℝ) :=
  1056*(b-h) ≤ h ∨ (b ≤ 1/8 ∧ 132*(b-h) ≤ h)

theorem Room.trim (hc : Room a b) (hl : a ≤ h) : Room h b := by
  rcases hc with he|⟨hu,he⟩
  · exact Or.inl (by linarith only [hl,he])
  exact Or.inr ⟨hu,by linarith only [hl,he]⟩

theorem Room.geometric (hc : Room a b) (hl : a ≤ b) :
    (b-a)*((32+1)/4)*aperture (mid a (b-a)) ≤ mid a (b-a) := by
  have hh := midpoint (a:=a) (sub_nonneg.mpr hl)
  rcases hc with he|⟨hu,he⟩
  · have hv := mul_le_mul_of_nonneg_left (aperture_range (mid a (b-a))).2 (sub_nonneg.mpr hl)
    linarith only [hv,he,hh.1]
  rw [aperture,if_pos (by linarith only [hu,hh.2])]
  linarith only [he,hh.1]

variable (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
  (hm : m ∈ Icc 2 3) (hj : j ≤ 30)
include ht hg hm hj

theorem panel_error (hh : 0 < h) (hl : h ≤ b) (hb : b ≤ Real.pi) (hc : Room h b) :
    |(∫ s in h..b, modes m F h s j) - Moments.value (fun s => modes m F h s j) h (b-h)| ≤
      (b-h)*modeUnit := by
  rcases hl.eq_or_lt with he|he
  · rw [he]
    simp only [intervalIntegral.integral_same,Moments.value,sub_self,zero_mul,abs_zero,le_refl]
  have hm' := mode_disc ht hg hm hh le_rfl
    (show h+(b-h) ≤ Real.pi by linarith only [hb]) (sub_pos.mpr he) hj (hc.geometric he.le)
  have hv := hm'.cost (by norm_num) (sub_pos.mpr he)
  rw [add_sub_cancel] at hv
  exact hv

end
end VortexM2.Relay
