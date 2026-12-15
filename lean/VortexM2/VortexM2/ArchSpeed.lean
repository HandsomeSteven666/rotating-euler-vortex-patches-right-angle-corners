import VortexM2.ArchPotential

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

theorem exp_bounds {arg l h : ℚ} (ha : 0 ≤ arg) (hu : arg < Panels.N)
    (hl : l ≤ Panels.lo arg) (hh : Panels.hi arg ≤ h) :
    Real.exp arg ∈ Icc (l:ℝ) (h:ℝ) := by
  obtain ⟨h₁,h₂⟩ := Panels.sound ha hu
  exact ⟨(Rat.cast_le.mpr hl).trans h₁,h₂.trans (Rat.cast_le.mpr hh)⟩

abbrev roof : ℝ := 9/2
abbrev factor := height 8 roof

theorem e9 : Real.exp (9/8) ∈ Icc (30802/10000) (30803/10000) := by
  simpa using exp_bounds (arg := 9/8) (l := 30802/10000) (h := 30803/10000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem drop : Real.exp (-(9/8)) ∈ Icc (3246/10000) (3247/10000) := by
  rw [Real.exp_neg,← one_div,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith [e9.1,e9.2]

theorem height_bounds : factor ∈ Icc (27/10) (2702/1000) := by
  unfold factor height weight roof
  rw [show -(2/((8:ℕ):ℝ))*(9/2) = -(9/8) by norm_num]
  norm_num
  constructor <;> linarith [drop.1,drop.2]

theorem margin : 7/16 < rectJb (2/((8:ℕ):ℝ)) roof := by
  unfold rectJb roof
  rw [show -(2/((8:ℕ):ℝ))*(9/2) = -(9/8) by norm_num]
  have h := drop.1
  norm_num at h ⊢
  linarith only [h]

theorem fast (hm : 8 ≤ m) (w : Cone L U M κ) (hg : G ∈ strip L U)
    (hs : Solves m G) (hc : 7/16 < rectJb (2/m) M) : 1/4 < speed m G := by
  have hm1 : 1 ≤ m := by omega
  have hm9 : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  let b := 2/(m:ℝ)
  have hb : 0 < b := by unfold b; positivity
  let t := G Real.pi
  have ht : t ≤ M := (interior_height w hg ⟨Real.pi_pos,le_rfl⟩).2
  have hf : flux m G ≤ height m t :=
    (flux_bounds hm1 (Monotone.measurable hg.2)
      (fun s h1 h2 => (interior_height w hg ⟨h1,h2⟩).1)
      (M := t) (fun _ h => hg.2 h.2)).2
  by_contra! hbad
  have hA : 1/(2*b) ≤ flux m G := by
    have hh : 1/4 ≤ flux m G / m := by unfold speed at hbad; linarith
    rw [le_div_iff₀ hm0] at hh
    rwa [show 1/(2*b) = (1:ℝ)/4*m by unfold b; rw [← mul_div_assoc, div_div_eq_mul_div]; ring]
  have ht0 : 1/(2*b) ≤ (1 - Real.exp (-b*t))/b := hA.trans hf
  have hexp : Real.exp (-b*t) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) hb] at ht0
    nlinarith
  have hlog : -b*t ≤ Real.log (1/2) := (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
  rw [one_div,Real.log_inv] at hlog
  have ht3 : 11/4 ≤ t := by
    have hu : 11/4*b ≤ 11/16 := by
      unfold b
      rw [← mul_div_assoc,div_le_iff₀ hm0]
      linarith
    by_contra! hlt
    linarith [mul_lt_mul_of_pos_left hlt hb,Real.log_two_gt_d9]
  have ht1 : 1/(2*b) ≤ t := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.log_two_gt_d9]
  have hJ := hc.trans_le (rectJb_antitone hb ht1 ht)
  rw [rectJb_eq_sub hb.ne'] at hJ
  change 7/16 < height m t / (2*b) - rectPotential b t at hJ
  have hh : 0 ≤ height m t := (show 0 ≤ 1/(2*b) by positivity).trans (hA.trans hf)
  have hz : potential m G Real.pi t = height m t * flux m G :=
    sub_eq_zero.mp (hs _ ⟨Real.pi_pos,le_rfl⟩)
  have hu : potential m G Real.pi t ≤ rectPotential b t + 7/16 := top_potential hm1 w hg ht3
  have hp := mul_le_mul_of_nonneg_left hA hh
  rw [← mul_div_assoc,mul_one] at hp
  linarith

#print axioms margin
#print axioms fast

end
end VortexM2.Arch
