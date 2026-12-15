import VortexM2.CrestTail
import VortexM2.CrestFit
import VortexM2.CrestVerified

open Set MeasureTheory
namespace VortexM2.Crest
open Ridge BInt
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)

def radial (m : ℕ) := if m=2 then expTwo else expThree
def density (m : ℕ) := if m=2 then expTwo else weightThree

structure Sample (m i : ℕ) (y : ℝ) : Prop where
  angleFit : Fits (coord (node i)) (angle i) 100
  expFit : Fits (val y) (readAt (radial m) i) 300000000
  wFit : Fits (P*Sector.weight m y) (readAt (density m) i) 300000000

theorem sample_aux {bs : List BInt} {cs : List ℚ} {T : ℕ} (hi : i ∈ Icc 3 128)
    (h : setup i = true) (hc : Valid bs cs) (he : profile bs T i = true)
    (hy : |y - candidateProfile cs (node i)| ≤ 1/1000000) :
    (wide bs i).Encloses y ∧ Fits (val y) (readAt T i) 300000000 := by
  simp only [profile,Bool.and_eq_true,decide_eq_true_eq] at he
  have hp : 0 < i := lt_of_lt_of_le (by decide) hi.1
  have hw := wide_ok (params_ok hp h) hc ⟨hp,hi.2⟩ he.1.1 he.1.2 hy
  exact ⟨hw,expo_ok hw he.2⟩

theorem sample2 (hi : i ∈ Icc 3 128)
    (hy : |y - candidateProfile newCoefficients (node i)| ≤ 1/1000000) :
    Sample 2 i y := by
  have h := verified hi
  simp only [test,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hp,ht⟩,he⟩,_⟩,_⟩ := h
  have hr := (sample_aux hi hp valid2 he hy).2
  refine ⟨trig_ok ht,hr,?_⟩
  rw [show P*Sector.weight 2 y = val y by norm_num [Sector.weight,val]]
  exact hr

theorem sample3 (hi : i ∈ Icc 3 128)
    (hy : |y - candidateProfile Low.c3 (node i)| ≤ 1/1000000) :
    Sample 3 i y := by
  have h := verified hi
  simp only [test,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hp,ht⟩,_⟩,he⟩,hw⟩ := h
  obtain ⟨hv,hr⟩ := sample_aux hi hp valid3 he hy
  refine ⟨trig_ok ht,hr,?_⟩
  simp only [w3,Bool.and_eq_true] at hw
  have hy' := encloses_divNat_of_true (encloses_mul_of_true encloses_twoB hv hw.1.1) hw.1.2
  rw [show P*Sector.weight 3 y = val (2*y/(↑(3:ℕ):ℝ)) by
    unfold Sector.weight val
    rw [show -(2/((3:ℕ):ℝ))*y = -(2*y/(↑(3:ℕ):ℝ)) by ring]]
  exact expo_ok hy' hw.2

end
end VortexM2.Crest
