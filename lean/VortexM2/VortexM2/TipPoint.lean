import VortexM2.TipInner
import VortexM2.TipOuter

open Set MeasureTheory Filter
namespace VortexM2.Tip
open Sector Band
noncomputable section
variable {m : ℕ} {d s y t z : ℝ}

def core (d s : ℝ) := -2+4*(Real.log s-Real.log d)
def ring1 (d s : ℝ) := 139/100*d*s⁻¹-7/2*d^2*(s^2)⁻¹
def ring2 (d s : ℝ) := 3/4*d*s⁻¹
def profile (d s : ℝ) :=
  37/50*d + (Ioc 0 d).indicator (core d) s +
    (Ioc d (1/100)).indicator (ring1 d) s +
    (Ioc (1/100) (2/5)).indicator (ring2 d) s

theorem point (hm : 5 ≤ m) (hd : d ∈ Cell.Tiny) (ht : t ∈ Cell.Range d)
    (hs : Regular d s) (hy : InWall m s y) :
    profile d s ≤ weight m y * kernelW d t s y := by
  have hb : 37/50*d ≤ weight m y * (2*t) := by
    linarith only [mul_le_mul (weight_box hm hy).1 ht.1
      (by linarith [hd.1]) (Real.exp_pos _).le]
  suffices h : (Ioc 0 d).indicator (core d) s + (Ioc d (1/100)).indicator (ring1 d) s +
      (Ioc (1/100) (2/5)).indicator (ring2 d) s ≤ weight m y * delta d t s y by
    unfold delta at h
    unfold profile
    linarith only [h,hb]
  have hn := tiny hd
  rcases le_or_gt s d with e|e
  · rw [indicator_of_mem (show s ∈ Ioc 0 d from ⟨hs.1.1,e⟩),
      indicator_of_not_mem (show s ∉ Ioc d (1/100) from fun h => h.1.not_le e),
      indicator_of_not_mem (show s ∉ Ioc (1/100) (2/5) from fun h => by linarith [h.1]),
      add_zero,add_zero]
    exact inner hm hd ht hs e hy
  rw [indicator_of_not_mem (show s ∉ Ioc 0 d from fun h => e.not_le h.2),zero_add]
  rcases le_or_gt s (1/100) with f|f
  · rw [indicator_of_mem (show s ∈ Ioc d (1/100) from ⟨e,f⟩),
      indicator_of_not_mem (show s ∉ Ioc (1/100) (2/5) from fun h => h.1.not_le f),add_zero]
    simpa only [ring1,div_eq_mul_inv] using annulus hm hd ht hs f hy
  rw [indicator_of_not_mem (show s ∉ Ioc d (1/100) from fun h => f.not_le h.2),zero_add]
  rcases le_or_gt s (2/5) with g|g
  · rw [indicator_of_mem (show s ∈ Ioc (1/100) (2/5) from ⟨f,g⟩)]
    simpa only [ring2,div_eq_mul_inv] using collar hm hd ht hs ⟨f,g⟩ hy
  rw [indicator_of_not_mem (show s ∉ Ioc (1/100) (2/5) from fun h => g.not_le h.2)]
  exact remote hd ht hs g hy

end
end VortexM2.Tip
