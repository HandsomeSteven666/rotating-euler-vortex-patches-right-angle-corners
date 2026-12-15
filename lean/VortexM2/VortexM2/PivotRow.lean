import VortexM2.PivotNear

open Set MeasureTheory Filter
namespace VortexM2.Pivot
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}

def massTerm (m : ℕ) (F : ℝ → ℝ) (d r p s : ℝ) :=
  weight m (F s) * (if 2*d ≤ s ∧ p ≤ s then wave d (F d) s (F s)/s
    else close d r p (F d) s (F s)/d)

def rowTerm (m : ℕ) (F : ℝ → ℝ) (d r p s : ℝ) :=
  weight m (F s) * (if 2*d ≤ s ∧ p ≤ s then scaled m d (F d) s (F s)/s
    else (s/d * close d r p (F d) s (F s) - 2*(height m (F d)/d)*fluxPart s (F s))/d)

theorem outside (F : ℝ → ℝ) (hd : d ∈ Ioc 0 Real.pi) (hr : r ∈ Ioc 0 d) (hp : 0 < p)
    (hs : Regular d s) (hx : 2*d ≤ s ∧ p ≤ s) :
    Clip.layer m F d r p s = weight m (F s) * kernelW d (F d) s (F s) ∧
    Clip.reduced m F d r p s = s * (weight m (F s) * K m d (F d) s (F s)) := by
  have hl : Clip.loss m F d r s = 0 := by
    rw [Clip.loss,Clip.outside (Ioc_subset_Icc_self hd) hr hs
      (by linarith only [hr.2,hx.1]),mul_zero]
  rw [Clip.layer_eq,Clip.row_eq,Clip.reduced_eq,Clip.raw_eq,Clip.extra_out m F hp hs.1 hx.2,
    hl,sub_zero,add_zero,mul_zero,sub_zero,add_zero]
  exact ⟨rfl,rfl⟩

theorem rows (hm : m = 2 ∨ m = 3) (F : ℝ → ℝ)
    (hd : d ∈ Ioc 0 Real.pi) (hr : r ∈ Ioc 0 d) (hp : 0 < p) (hs : Regular d s) :
    Clip.layer m F d r p s = d * massTerm m F d r p s ∧
    Clip.reduced m F d r p s = d^2 * rowTerm m F d r p s := by
  unfold massTerm rowTerm
  have hd' := hd.1
  have hs' := hs.1.1
  by_cases hx : 2*d ≤ s ∧ p ≤ s
  · obtain ⟨ha,hb⟩ := outside (m:=m) F hd hr hp hs hx
    rw [if_pos hx,if_pos hx,ha,hb,wave_eq hd hs,reduced_eq hm hd hs]
    constructor <;> ring
  rw [if_neg hx,if_neg hx,close_eq hd' hr.1 hp,flux_eq hs' (side hd hs (F d) (F s)).1,
    Clip.reduced,Clip.layer]
  constructor <;> field_simp
  ring

end
end VortexM2.Pivot
