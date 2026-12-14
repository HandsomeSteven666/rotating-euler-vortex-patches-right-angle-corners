import VortexM2.SourcePrefix
import VortexM2.M2LocalClosure
import VortexM2.Tier1HighSymmetryClosure

open Set MeasureTheory
namespace VortexM2.Prefix
open TracePanel RootGrid
noncomputable section

def trace (d : ℝ) := realFullTrace d (initialNewtonProfile d) (deriv initialNewtonProfile d)
def rest (L : ℝ) :=
  let d := Real.pi * Real.exp (1-L)
  ((1/(4*Real.pi)) * ∫ s in cutoff..Real.pi, trace d s) / (d * endpointWeight d)

theorem scale_le {d : ℝ} (hd : Wide d) :
    (1/(4*Real.pi)) / (d*endpointWeight d) ≤ 1/floorD ∧
    (1/(4*Real.pi*d^2*endpointWeight d)) ≤ 1/floorD^2 := by
  have hp := floor_pos.trans_le hd.1
  have hL : 1 ≤ endpointWeight d := endpointWeight_ge_one ⟨d,hp.le,hd.2⟩ hp
  have hπ : 1 ≤ 4*Real.pi := by linarith [Real.pi_gt_three]
  constructor
  · rw [div_div]
    exact one_div_le_one_div_of_le floor_pos (hd.1.trans
      ((le_mul_of_one_le_right hp.le hL).trans (le_mul_of_one_le_left (by nlinarith) hπ)))
  exact one_div_le_one_div_of_le (pow_pos floor_pos 2)
    ((pow_le_pow_left₀ floor_pos.le hd.1 2).trans ((le_mul_of_one_le_left (sq_nonneg _) hπ).trans
      (le_mul_of_one_le_right (by positivity) hL)))

theorem new_range {s : ℝ} (hs : s ∈ Ioc 0 Real.pi) : initialNewtonProfile s ∈ Icc 0 16 := by
  have g := newCenter_goodProfile 0 (by simp [radius])
  exact ⟨g.nonneg s hs,(g.cap s hs).trans (by linarith [Real.pi_lt_d2])⟩

theorem trace_cap {d s : ℝ} (hd : Wide d) (hp : d < Real.pi) (hs : s ∈ Ioc 0 cutoff) :
    |trace d s| ≤ major s := by
  let G := initialNewtonProfile
  have hd' : d ∈ Ioo 0 Real.pi := ⟨floor_pos.trans_le hd.1,hp⟩
  have hs' : s ∈ Ioo 0 Real.pi := ⟨hs.1,hs.2.trans_lt cut_pi⟩
  have hy : G s ∈ Icc 0 16 := new_range ⟨hs'.1,hs'.2.le⟩
  have ht : G d ∈ Icc 0 16 := new_range ⟨hd'.1,hd'.2.le⟩
  have hn : 0 ≤ kernelN s (G s) :=
    sub_nonneg.mpr ((Real.cos_le_one _).trans (Real.one_le_cosh _))
  have hm : 0 ≤ kernelDminus d (G d) s (G s) :=
    sub_nonneg.mpr ((Real.cos_le_one _).trans (Real.one_le_cosh _))
  have he := realFullTrace_eq_forcing_integrand (d := d) hs' hn hm
  dsimp only at he
  rw [← initial_profile_deriv_eq_mono hs'] at he
  have hw := kernels hd hs ht hy
  have hb (a b : ℝ) (ha : |a| ≤ 22) :
      |a * (Real.exp (-G s)*b)| ≤ 22*|b| := by
    rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul ha (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.1))) (by positivity) (by norm_num)
  rw [trace,he]
  apply (abs_sub _ _).trans
  refine (add_le_add (hb _ _ (initial_real_slope_bound hs')) (hb _ _ (initial_real_slope_bound hd'))).trans ?_
  unfold major
  dsimp only [G] at *
  linarith [hw.1,hw.2,Real.log_nonpos hs.1.le (hs.2.trans cut_small)]

theorem wide_L {L : ℝ} (hl : L ∈ Ioc 1 65) :
    Wide (Real.pi * Real.exp (1-L)) ∧ Real.pi * Real.exp (1-L) < Real.pi := by
  have h : Real.pi * Real.exp (1-L) < Real.pi :=
    mul_lt_of_lt_one_right Real.pi_pos (Real.exp_lt_one_iff.mpr (by linarith [hl.1]))
  refine ⟨⟨?_,h.le⟩,h⟩
  apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [Real.pi_gt_three]))
  rw [← Real.log_le_log_iff floor_pos (Real.exp_pos _),Real.log_exp,floorD,Real.log_zpow]
  push_cast
  linarith [two_thirds_lt_log_two,hl.2]

theorem trace_tail {L : ℝ} (hl : L ∈ Ioc 1 65) :
    |fullTraceAt L - rest L| ≤ 1/10^100 := by
  let d := Real.pi * Real.exp (1-L)
  obtain ⟨hd,hp⟩ := wide_L hl
  have h : |(∫ s in (0:ℝ)..Real.pi, trace d s) - ∫ s in cutoff..Real.pi, trace d s| ≤ err := by
    simpa only [one_mul] using truncate_estimate (F := trace d) zero_le_one
      (realFullTrace_intervalIntegrable ⟨floor_pos.trans_le hd.1,hp⟩)
      (fun _ hs => by rw [one_mul];exact trace_cap hd hp hs)
  have hd0 : 0 < d := floor_pos.trans_le hd.1
  have hL : 0 < endpointWeight d := zero_lt_one.trans_le (endpointWeight_ge_one ⟨d,hd0.le,hp.le⟩ hd0)
  change |(1/(4*Real.pi)) * (∫ s in (0:ℝ)..Real.pi, trace d s) / (d*endpointWeight d) -
    (1/(4*Real.pi)) * (∫ s in cutoff..Real.pi, trace d s) / (d*endpointWeight d)| ≤ _
  rw [← sub_div,← mul_sub,mul_div_right_comm,abs_mul,
    abs_of_pos (by positivity : 0 < (1/(4*Real.pi))/(d*endpointWeight d))]
  exact (mul_le_mul (scale_le hd).1 h (abs_nonneg _) (one_div_nonneg.mpr floor_pos.le)).trans
    (by norm_num [floorD,err])

theorem node_lower {n j : ℕ} (hj : j < n) : -1 < node n j := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hj' : 2*(j:ℝ)+1 < 2*n := by exact_mod_cast (show 2*j+1 < 2*n by omega)
  have h : theta n j < Real.pi := by
    rw [theta,div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hj' Real.pi_pos]
  have he := Real.cos_lt_cos_of_nonneg_of_le_pi
    (show 0 ≤ theta n j by unfold theta; positivity) le_rfl h
  rw [Real.cos_pi] at he
  exact he

def located (p : Panel) : Bool := decide (40 ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ 2600)
theorem located_all : panels.all located = true := by decide +kernel

theorem root_L {p : Panel} (hp : p ∈ panels) {j : ℕ} (hj : j < p.coeffs.length) :
    param p (node p.coeffs.length j) ∈ Ioc 1 65 := by
  have h := List.all_eq_true.mp located_all p hp
  simp only [located,decide_eq_true_eq] at h
  have ha : 40 ≤ (p.lo:ℝ) := by exact_mod_cast h.1
  have hb : (p.lo:ℝ) < p.hi := by exact_mod_cast h.2.1
  have hc : (p.hi:ℝ) ≤ 2600 := by exact_mod_cast h.2.2
  have ht := (node_mem p.coeffs.length j).2
  have h1 := node_lower hj
  unfold param
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < node p.coeffs.length j+1 by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hb.le)]

theorem all_nodes {p : Panel} (hp : p ∈ panels) {j : ℕ} (hj : j < p.coeffs.length) :
    |(fullTraceAt ∘ param p) (node p.coeffs.length j) -
      (rest ∘ param p) (node p.coeffs.length j)| ≤ 1/10^100 := trace_tail (root_L hp hj)

#print axioms all_nodes
end
end VortexM2.Prefix
