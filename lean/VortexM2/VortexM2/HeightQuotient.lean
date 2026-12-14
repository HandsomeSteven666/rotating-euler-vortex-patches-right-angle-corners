import VortexM2.SourceBlock
import VortexM2.ImageLayer
import VortexM2.ImageQuotient

/-! The physical height quotient is antitone on all positive heights for
a measurable bounded monotone profile. The two comparisons use opposite
orders of integration over exactly the same subgraph. -/
open Set MeasureTheory Filter
namespace VortexM2.Reflected
open Sector Band Source
noncomputable section
variable {m : ℕ} {d t u s M κ : ℝ} {G : ℝ → ℝ}

theorem w_cont (m : ℕ) (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (t : ℝ) :
    Continuous (fun y => W m d t (s,y)) := by
  obtain ⟨a,b,c⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have h : Continuous (kernelW d t s) := continuous_iff_continuousAt.mpr fun y =>
    (kernelW_deriv_source d t s y (kernelN_ne_of_cos_lt a y)
      (kernelN_ne_of_cos_lt b (t-y)) (kernelN_ne_of_cos_lt c (t-y))).continuousAt
  exact (weight_cont m).mul h

def piece (m : ℕ) (b t a : ℝ) := ∫ y in (0:ℝ)..a, weight m y*delta b t y

theorem split (m : ℕ) (G : ℝ → ℝ) (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s) (t : ℝ) :
    cols G (W m d t) s - cols G (W m d (-t)) s =
      4*t*(∫ y in (0:ℝ)..G s, weight m y) + piece m (Real.cos (s-d)) t (G s) +
        piece m (Real.cos (s+d)) t (G s) := by
  obtain ⟨_,hm,hp⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have hc := weight_cont m
  have h1 := (hc.mul (continuous_delta hm t)).intervalIntegrable (μ := volume) 0 (G s)
  have h2 := (hc.mul (continuous_delta hp t)).intervalIntegrable (μ := volume) 0 (G s)
  have h0 := (hc.intervalIntegrable (μ := volume) 0 (G s)).const_mul (4*t)
  unfold cols piece
  rw [← intervalIntegral.integral_sub ((w_cont m hd hs t).intervalIntegrable _ _)
    ((w_cont m hd hs (-t)).intervalIntegrable _ _),← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h0 h1,← intervalIntegral.integral_add (h0.add h1) h2]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [W,delta,logD,D,kernelW,kernelDminus,kernelDplus,show -t-y = -(t+y) by ring,
    Real.cosh_neg]
  ring

theorem cols_dec (m : ℕ) (hg : Cap G M κ) (hd : d ∈ Icc 0 Real.pi) (hs : Regular d s)
    (ht : 0 < t) (htu : t ≤ u) :
    (cols G (W m d u) s - cols G (W m d (-u)) s)/u ≤
      (cols G (W m d t) s - cols G (W m d (-t)) s)/t := by
  have hu := ht.trans_le htu
  obtain ⟨_,hm,hp⟩ := regular_cos_angles hd hs.1 hs.2.1 hs.2.2
  have hh (b : ℝ) (hb : Real.cos b < 1) :
      piece m (Real.cos b) u (G s) / u ≤ piece m (Real.cos b) t (G s) / t :=
    weighted m ⟨Real.neg_one_le_cos _,hb⟩ (hg s hs.1).1 ht htu
  rw [split m G hd hs u,split m G hd hs t,add_div,add_div,add_div,add_div]
  exact add_le_add (add_le_add (le_of_eq (by field_simp; ring)) (hh _ hm)) (hh _ hp)

theorem quotient (m : ℕ) (hG : Monotone G) (hg : Cap G M κ) (hd : d ∈ Icc 0 Real.pi) :
    AntitoneOn (fun t => potential m G d t/t) (Ioi 0) := by
  intro t ht u _ htu
  have hm := hG.measurable
  have hi (v : ℝ) := cols_int hm hg (w_int m M v hd)
  have h1 : (block M G (W m d u) - block M G (W m d (-u)))/u ≤
      (block M G (W m d t) - block M G (W m d (-t)))/t := by
    have hv (v : ℝ) := block_eq hm hg (w_int m M v hd)
    rw [hv,hv,hv,hv,← integral_sub (hi u) (hi (-u)),← integral_sub (hi t) (hi (-t)),
      ← integral_div,← integral_div]
    exact integral_mono_ae (((hi u).sub (hi (-u))).div_const _)
      (((hi t).sub (hi (-t))).div_const _)
      ((regular_ae d).mono (fun _ hs => cols_dec m hg hd hs ht htu))
  obtain ⟨hu',heu⟩ := layers m hm hg hd (-u)
  obtain ⟨ht',het⟩ := layers m hm hg hd (-t)
  have h2 : block M G (W m d (-u))/u ≤ block M G (W m d (-t))/t := by
    rw [heu,het,← integral_div,← integral_div]
    apply integral_mono_ae (hu'.div_const _) (ht'.div_const _)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 M) measurableSet_Ioc] with y hy
    change layer m G (-u) d y/u ≤ layer m G (-t) d y/t
    rw [(layer_cut m hG (-u) y).2,(layer_cut m hG (-t) y).2,
      mul_div_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (reflected (layer_cut m hG t y).1 hd hy.1 ht htu)
      (Real.exp_pos _).le
  change potential m G d u/u ≤ potential m G d t/t
  rw [potential_eq m hm hg hd,potential_eq m hm hg hd,mul_div_assoc,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sub_div,sub_div] at h1
  linarith

#print axioms quotient
end
end VortexM2.Reflected
