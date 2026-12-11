import VortexM2.WideComplexCheb
import VortexM2.ActualComplexProfileBounds

open Set
namespace VortexM2

theorem complexProfile_wide_close {x : ℝ} {z : ℂ} (hx : x∈Icc (1:ℝ) 2)
    (hz : ‖z-(x:ℂ)‖≤1/512) :
    ‖complexNewCenter z-complexNewCenter (x:ℂ)‖≤260*‖z-(x:ℂ)‖ := by
  have hxi : x∈Ioo (0:ℝ) Real.pi := ⟨by linarith [hx.1],by linarith [hx.2,Real.pi_gt_d2]⟩
  have hz' := hz.trans (by norm_num : (1/512:ℝ)≤1/16)
  let q := complexCenterZ z
  let q₀ := complexCenterZ (x:ℂ)
  let v := 2*q-1
  let v₀ := 2*centerZ x-1
  have hZ := complexCenterZ_regular_close hx hz'
  change ‖q-q₀‖≤(5/2)*‖z-(x:ℂ)‖ at hZ
  have hv := centerZ_regular_bounds hx
  have hq₀ : ‖q₀‖≤10/11 := by
    dsimp only [q₀]
    rw [complexCenterZ_real hxi,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hv.1])]
    exact hv.2
  have hq : ‖q‖≤1 := by
    have he : q=q-q₀+q₀ := by ring
    have hn := norm_add_le (q-q₀) q₀
    rw [← he] at hn
    linarith [hZ,hz,hq₀]
  have hv₀ : |v₀|≤9/10 := by
    apply abs_le.mpr
    dsimp [v₀]
    exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have he : v-(v₀:ℂ)=2*(q-q₀) := by
    unfold v v₀ q₀
    rw [complexCenterZ_real hxi]
    push_cast
    ring
  have hvc : ‖v-(v₀:ℂ)‖≤5*‖z-(x:ℂ)‖ := by
    rw [he,norm_mul,Complex.norm_ofNat]
    linarith
  have hvc' : ‖v-(v₀:ℂ)‖≤1/60 := by linarith
  have hP := complexCenterPoly_wide_close hv₀ hvc'
  let P := complexCenterPolynomial q
  let P₀ := complexCenterPolynomial q₀
  have hPnorm : ‖P‖≤3 := by
    simpa only [P,complexCenterPolynomial,show newCoefficients.length=96 by decide,v] using hP.1
  have hPdist : ‖P-P₀‖≤120*‖z-(x:ℂ)‖ := by
    have hv₀eq : (v₀:ℂ)=2*q₀-1 := by
      unfold v₀ q₀
      rw [complexCenterZ_real hxi]
      push_cast
      rfl
    have ht := hP.2
    dsimp only at ht
    rw [hv₀eq] at ht
    have hh : ‖P-P₀‖ ≤ 24*‖v-(v₀:ℂ)‖ := by
      simpa only [P,P₀,complexCenterPolynomial,show newCoefficients.length=96 by decide,v,hv₀eq] using ht
    linarith
  have hqP : ‖1-q*P‖≤4 := by
    have h := (norm_sub_le (1:ℂ) (q*P))
    rw [norm_one,norm_mul] at h
    linarith [mul_le_mul hq hPnorm (norm_nonneg P) (by norm_num : (0:ℝ)≤1)]
  have hdiff : ‖q*P-q₀*P₀‖≤128*‖z-(x:ℂ)‖ := by
    rw [show q*P-q₀*P₀=(q-q₀)*P+q₀*(P-P₀) by ring]
    have hh := norm_add_le ((q-q₀)*P) (q₀*(P-P₀))
    rw [norm_mul,norm_mul] at hh
    have ha := mul_le_mul hZ hPnorm (norm_nonneg _) (by positivity : 0≤(5/2)*‖z-(x:ℂ)‖)
    have hb := mul_le_mul (hq₀.trans (by norm_num : (10/11:ℝ)≤1)) hPdist (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    nlinarith only [hh,ha,hb,norm_nonneg (z-(x:ℂ))]
  have hA₀ : ‖complexCenterA (x:ℂ)‖≤2 := by
    have hA : centerA x≤x := by
      unfold centerA
      have hh := div_nonneg (show 0≤x by linarith [hx.1]) (by positivity : 0≤2*Real.pi)
      exact mul_le_of_le_one_right (by linarith [hx.1]) (by linarith)
    have hA0 : 0≤centerA x := by
      unfold centerA
      exact mul_nonneg (by linarith [hx.1]) (sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0<2*Real.pi)).2
        (by linarith [hx.2,Real.pi_gt_d2])))
    rw [complexCenterA_real,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA0]
    exact hA.trans hx.2
  let A := complexCenterA z
  let A₀ := complexCenterA (x:ℂ)
  change ‖A*(1-q*P)-A₀*(1-q₀*P₀)‖≤_
  rw [show A*(1-q*P)-A₀*(1-q₀*P₀)=(A-A₀)*(1-q*P)-A₀*(q*P-q₀*P₀) by ring]
  have ht := norm_sub_le ((A-A₀)*(1-q*P)) (A₀*(q*P-q₀*P₀))
  rw [norm_mul,norm_mul] at ht
  have hc := mul_le_mul (complexCenterA_regular_close hx hz') hqP (norm_nonneg _) (norm_nonneg _)
  have hd := mul_le_mul hA₀ hdiff (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
  linarith


#print axioms complexProfile_wide_close
end VortexM2
