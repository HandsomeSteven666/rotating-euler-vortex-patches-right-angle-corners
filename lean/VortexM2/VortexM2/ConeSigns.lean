import VortexM2.ConeNear
import VortexM2.ConeFar
import VortexM2.BandRegular

/-! The two signs at the corner follow uniformly for measurable profiles
in any fixed two-sided linear cone. No smoothness or equation is used. -/
open Set MeasureTheory Filter Topology
namespace VortexM2.Band
open Sector
/-- Signs at two straight rays, arbitrarily close to slope one. -/
def CornerSigns (m : ℕ) (G : ℝ → ℝ) :=
  ∀ r ∈ Ioo (0:ℝ) 1, ∀ᶠ s in 𝓝[>] (0:ℝ),
    0 < H m G s ((1-r)*s) ∧ H m G s ((1+r)*s) < 0

end VortexM2.Band

namespace VortexM2.Corner
open Sector
noncomputable section
variable {m : ℕ} {k c d t q a Y : ℝ} {G : ℝ → ℝ}

def farC (k : ℝ) := k*(Real.pi*base k + coeff k/4)

theorem far (hm : 2 ≤ m) (hk : 1 ≤ k) (hc : 0 < c)
    (hd : 0 < d) (h4 : 4*d ≤ Real.pi) (ht0 : 0 ≤ t) (ht : t ≤ 2*d)
    (hq : |q| = 1) (ha : 0 < a) (he : q*(d^2-t^2) = a*d^2)
    (hG : Cap G Y k) (hL : ∀ s ∈ Ioc 0 Real.pi, c*s ≤ G s)
    (hi : IntervalIntegrable (fun s => inner m d s (G s) t) volume (4*d) Real.pi) :
    d^2*(a*gamma k c*Real.log (Real.pi/(4*d))-farC k) ≤
      q*(∫ s in 4*d..Real.pi, inner m d s (G s) t) := by
  have hk0 : 0 < k := by linarith
  have h4p : 0 < 4*d := by positivity
  have h1 : ContinuousOn (fun s : ℝ => s⁻¹) (Icc (4*d) Real.pi) :=
    continuousOn_id.inv₀ (fun s hs => (h4p.trans_le hs.1).ne')
  have h2 : ContinuousOn (fun s : ℝ => (s^2)⁻¹) (Icc (4*d) Real.pi) :=
    (continuousOn_id.pow 2).inv₀ (fun s hs => pow_ne_zero _ (h4p.trans_le hs.1).ne')
  have hA := (h1.intervalIntegrable_of_Icc h4 (μ := volume)).const_mul (a*d^2*gamma k c)
  have hB : IntervalIntegrable (fun _ : ℝ => base k*d^2) volume (4*d) Real.pi :=
    continuous_const.intervalIntegrable _ _
  have h2i := h2.intervalIntegrable_of_Icc h4 (μ := volume)
  have hC := h2i.const_mul (coeff k*d^3)
  have h := intervalIntegral.integral_mono_on h4
    (hA.sub ((hB.add hC).const_mul k)) (hi.const_mul q) (by
      intro s hs
      have hs' : s ∈ Ioc 0 Real.pi := ⟨h4p.trans_le hs.1,hs.2⟩
      obtain ⟨h0,_,hu⟩ := hG s hs'
      have hp := mul_le_mul_of_nonneg_left (lead_pos hk hc hs' (hL s hs') hu)
        (show 0 ≤ a*d^2 by positivity)
      have hx := column hm hk hs' hd hs.1 ht0 ht h0 hu
      have hz := abs_le.mp ((show |q*(inner m d s (G s) t - (d^2-t^2)*lead s (G s))| =
        |inner m d s (G s) t - (d^2-t^2)*lead s (G s)| by rw [abs_mul,hq,one_mul]).trans_le hx)
      rw [mul_sub,← mul_assoc q,he] at hz
      linarith only [hz.1,hp])
  have hder (s : ℝ) (hs : s ∈ uIcc (4*d) Real.pi) :
      HasDerivAt (fun x => -x⁻¹) ((s^2)⁻¹) s := by
    rw [uIcc_of_le h4] at hs
    simpa only [neg_neg] using (hasDerivAt_inv (h4p.trans_le hs.1).ne').neg
  have hsq : (∫ s in (4*d)..Real.pi, (s^2)⁻¹) = (4*d)⁻¹-Real.pi⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder h2i]
    ring
  rw [intervalIntegral.integral_sub hA ((hB.add hC).const_mul k),
      intervalIntegral.integral_const_mul,integral_inv_of_pos h4p Real.pi_pos,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_add hB hC,
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,hsq,
      intervalIntegral.integral_const_mul] at h
  apply le_trans _ h
  have hco : 0 ≤ coeff k := by unfold coeff; positivity
  have hbc : 0 ≤ base k := by unfold base; positivity
  have hE : (Real.pi-4*d)*(base k*d^2)+coeff k*d^3*((4*d)⁻¹-Real.pi⁻¹) ≤
      Real.pi*(base k*d^2) + coeff k*d^2/4 := by
    apply add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ h4p.le) (by positivity))
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr Real.pi_pos.le))
      (by positivity : 0 ≤ coeff k*d^3)).trans_eq ?_
    field_simp
    ring
  unfold farC
  linarith only [mul_le_mul_of_nonneg_left hE hk0.le]

theorem ray (hm : 2 ≤ m) (hk : 1 ≤ k) (hc : 0 < c)
    (hGm : Measurable G) (hG : Cap G Y k) (hL : ∀ s ∈ Ioc 0 Real.pi, c*s ≤ G s)
    (ht : t ∈ Icc (0:ℝ) 2) (hq : |q| = 1) (ha : 0 < q*(1-t^2)) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < q*H m G d (t*d) := by
  let a := q*(1-t^2)
  have hk0 : 0 < k := by linarith
  have ha' : 0 < a*gamma k c := mul_pos ha (by unfold gamma; positivity)
  have hlim : Tendsto (fun d : ℝ => Real.log (Real.pi/(4*d))) (𝓝[>] 0) atTop := by
    have h : Tendsto (fun d : ℝ => Real.pi/(4*d)) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv, mul_inv, mul_assoc,mul_comm,mul_left_comm] using
        tendsto_inv_nhdsGT_zero.const_mul_atTop (show 0 < Real.pi/4 by positivity)
    exact Real.tendsto_log_atTop.comp h
  have hs : ∀ᶠ d in 𝓝[>] (0:ℝ), d < Real.pi/(5*k) :=
    (eventually_lt_nhds (by positivity : 0 < Real.pi/(5*k))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hs,hlim.eventually
    (eventually_gt_atTop ((nearC k + farC k)/(a*gamma k c)))] with d hd hsmall hbig
  have hd0 : 0 < d := hd
  have hdπ : 5*(k*d) ≤ Real.pi := by
    rw [lt_div_iff₀ (by positivity)] at hsmall
    linarith
  have h4 : 4*d ≤ Real.pi := by nlinarith
  have ht0 : 0 ≤ t*d := mul_nonneg ht.1 hd0.le
  have ht2 := mul_le_mul_of_nonneg_right ht.2 hd0.le
  have hm1 : 1 ≤ m := by omega
  have hD : d ∈ Icc 0 Real.pi := ⟨hd0.le,by linarith⟩
  let J (s : ℝ) := inner m d s (G s) (t*d)
  have hi : IntegrableOn J (Ioc 0 Real.pi) volume := inner_int hm1 hD ht0 hGm hG
  have hi1 : IntervalIntegrable J volume 0 (4*d) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0:ℝ) ≤ 4*d)]
    exact hi.mono_set (Ioc_subset_Ioc_right h4)
  have hi2 : IntervalIntegrable J volume (4*d) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h4]
    exact hi.mono_set (Ioc_subset_Ioc_left (by positivity))
  have hn : |q*(∫ s in (0:ℝ)..4*d, J s)| ≤ nearC k*d^2 := by
    rw [abs_mul,hq,one_mul]
    exact near hm hk hd0 hdπ ht0 ht2 hG hi1
  have hf := far hm hk hc hd0 h4 ht0 ht2 hq (show 0 < a from ha)
    (by unfold a; ring) hG hL hi2
  have hb : nearC k + farC k < a*gamma k c*Real.log (Real.pi/(4*d)) := by
    rw [mul_comm]
    exact (div_lt_iff₀ ha').mp hbig
  rw [H_eq hm1 hD ht0 hGm hG,mul_left_comm q]
  apply mul_pos (by positivity)
  change 0 < q*(∫ s in Ioc 0 Real.pi, J s)
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,mul_add]
  unfold J at hn ⊢
  linarith only [(abs_le.mp hn).1,hf,mul_lt_mul_of_pos_left hb (sq_pos_of_pos hd0)]

theorem signs (hm : 2 ≤ m) (hk : 1 ≤ k) (hc : 0 < c)
    (hGm : Measurable G) (hG : Cap G Y k) (hL : ∀ s ∈ Ioc 0 Real.pi, c*s ≤ G s) :
    Band.CornerSigns m G := by
  intro r hr
  have h1 := ray hm hk hc hGm hG hL (t := 1-r) (q := 1)
    ⟨by linarith [hr.2],by linarith [hr.1]⟩ (by norm_num) (by nlinarith [hr.1,hr.2])
  have h2 := ray hm hk hc hGm hG hL (t := 1+r) (q := -1)
    ⟨by linarith [hr.1],by linarith [hr.2]⟩ (by norm_num) (by nlinarith [hr.1])
  filter_upwards [h1,h2] with d hd1 hd2
  exact ⟨by simpa using hd1,by simpa using hd2⟩

#print axioms signs
end
end VortexM2.Corner
