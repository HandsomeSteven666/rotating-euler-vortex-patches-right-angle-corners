import VortexM2.SourceRibbon
import VortexM2.WallEnd

/-! Uniform omission cost for mixed and unmixed contacts. The estimate
uses angular distance alone, including when d=π. -/
open Set MeasureTheory
namespace VortexM2.Source
open Sector
noncomputable section
variable {d s t y β : ℝ} {m : ℕ} {G : ℝ → ℝ}

theorem log_scale (hd : 0 < d) (hs : 0 < s) (hsd : s ≤ d)
    {z : ℝ} (hl : s^2/8 ≤ z) (hu : z ≤ 40*d^2) :
    |s*(Real.log z - 2*Real.log d)| ≤ 40*d := by
  have hp : 0 < z := (by positivity : 0 < s^2/8).trans_le hl
  have hh := Real.log_le_log (by positivity : 0 < s^2/8) hl
  have hh' := Real.log_le_log hp hu
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at hh
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hh'
  push_cast at hh hh'
  have ha := Real.log_le_sub_one_of_pos (div_pos hd hs)
  rw [Real.log_div hd.ne' hs.ne'] at ha
  have hb := mul_le_mul_of_nonneg_left ha hs.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hs.ne'] at hb
  have hc : 2*Real.log s - 8 ≤ Real.log z := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  have hu' : Real.log z ≤ 40+2*Real.log d := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 40)]
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hc hs.le,
      mul_le_mul_of_nonneg_left hu' hs.le,hb,hsd,hs]

theorem scaled_N (hd : 0 < d) (hs : 0 < s) (hsd : 4*s ≤ d)
    {x z : ℝ} (hx : s ≤ |x|) (hπ : |x| ≤ Real.pi)
    (hxd : |x| ≤ 2*d) (hz : |z| ≤ 2*d) (hz' : |z| ≤ 2) :
    |s*(Real.log (kernelN x z) - 2*Real.log d)| ≤ 40*d := by
  apply log_scale hd hs (by linarith)
  · refine le_trans ?_ (kernelN_angular_minorant hπ)
    have he : 1/8 ≤ 2/Real.pi^2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [Real.pi_pos,Real.pi_lt_d2]
    have hh := mul_le_mul he (pow_le_pow_left₀ hs.le hx 2) (sq_nonneg _) (by positivity)
    rw [sq_abs] at hh
    linarith
  have hc : Real.cosh 2 ≤ 8 := by
    rw [Real.cosh_eq,show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    have h := Real.exp_le_one_iff.mpr (show -((1:ℝ)+1) ≤ 0 by norm_num)
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [Wall.exp_one,Real.exp_pos 1]
  have ha := cosh_sub_one_quad (abs_nonneg z) hz'
  rw [Real.cosh_abs,sq_abs] at ha
  have hh := mul_le_mul hc (pow_le_pow_left₀ (abs_nonneg _) hz 2)
    (sq_nonneg _) (by norm_num)
  have hb := pow_le_pow_left₀ (abs_nonneg _) hxd 2
  rw [sq_abs] at hb hh
  unfold kernelN
  nlinarith only [one_sub_cos_le_quad x,ha,hh,hb,sq_nonneg d]

theorem prefix_W (hd : d ∈ Ioc 0 Real.pi) (hs : 0 < s) (hsd : 4*s ≤ d)
    (ht : t ∈ Icc 0 (8/5)) (htd : t ≤ 2*d)
    (hy : y ∈ Icc 0 (8/5)) (hys : y ≤ (7/5)*s) :
    s*|kernelW d t s y| ≤ 164*d := by
  have h : |t-y| ≤ 2*d := abs_le.mpr ⟨by linarith [ht.1],by linarith [hy.1]⟩
  have h' : |t-y| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1,hy.2],by linarith [hy.1,ht.2]⟩
  have ha := scaled_N hd.1 hs hsd (x := s) (le_abs_self s) (by rw [abs_of_pos hs];linarith [hd.2])
    (by rw [abs_of_pos hs];linarith) (z := y) (by rw [abs_of_nonneg hy.1];linarith)
    (by rw [abs_of_nonneg hy.1];linarith [hy.2])
  have hb : |s*(Real.log (kernelDminus d t s y) - 2*Real.log d)| ≤ 40*d :=
    scaled_N hd.1 hs hsd (x := s-d) (le_trans (by linarith) (neg_le_abs _))
      (abs_le.mpr ⟨by linarith [hd.2],by linarith [Real.pi_pos]⟩)
      (abs_le.mpr ⟨by linarith,by linarith⟩) h h'
  have hc : |s*(Real.log (kernelDplus d t s y) - 2*Real.log d)| ≤ 40*d := by
    rcases le_total (s+d) Real.pi with hu|hu
    · exact scaled_N hd.1 hs hsd (x := s+d) (by rw [abs_of_pos (by linarith)];linarith)
        (by rwa [abs_of_pos (by linarith)]) (by rw [abs_of_pos (by linarith)];linarith) h h'
    have he : kernelDplus d t s y = kernelN (s+d-2*Real.pi) (t-y) := by
      simp only [kernelDplus,kernelN,Real.cos_sub_two_pi]
    rw [he]
    exact scaled_N hd.1 hs hsd (le_trans (by linarith [hd.2]) (neg_le_abs _))
      (abs_le.mpr ⟨by linarith,by linarith [hd.2]⟩)
      (abs_le.mpr ⟨by linarith,by linarith [Real.pi_pos]⟩) h h'
  rw [show s*|kernelW d t s y| = |s*kernelW d t s y| by rw [abs_mul,abs_of_pos hs],abs_le]
  unfold kernelW
  rw [abs_le] at ha hb hc
  constructor <;> nlinarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hs,hsd,
    mul_nonneg hs.le ht.1,mul_le_mul_of_nonneg_left ht.2 hs.le]

theorem prefix_col (m : ℕ) (hg : Cap G (8/5) (7/5)) (hd : d ∈ Ioc 0 Real.pi)
    (ht : t ∈ Icc 0 (8/5)) (htd : t ≤ 2*d) (hβ : β ∈ Icc 0 t)
    (hs : 0 < s) (hsd : 4*s ≤ d) :
    ‖cols G (test m d t β) s‖ ≤ 400*d := by
  have hsπ : s ∈ Ioc 0 Real.pi := ⟨hs,by linarith [hd.2]⟩
  obtain ⟨h0,h1,h2⟩ := hg s hsπ
  refine le_trans (integrated h0 h2 hs _ (show 0 ≤ 240*d by linarith [hd.1]) ?_)
    (by linarith [hd.1])
  intro y hy
  have he : s * |weight m y*kernelW d t s y| ≤ 164*d := by
    rw [abs_mul,abs_of_pos (show 0 < weight m y from Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (weight_le _ hy.1.le))
      hs.le).trans (prefix_W hd hs hsd ht htd ⟨hy.1.le,hy.2.trans h1⟩ (hy.2.trans h2))
  have hf : 2*β*(s*|weight m y*kernelU s y|) ≤ 4*d*14 :=
    mul_le_mul (by linarith [hβ.2]) ((hu hsπ hy.1.le).trans (by linarith [Real.pi_lt_d2]))
      (mul_nonneg hs.le (abs_nonneg _)) (by linarith [hd.1])
  unfold test W V
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hs.le).trans
  rw [mul_add,abs_mul (2*β),abs_of_nonneg (by linarith [hβ.1] : 0 ≤ 2*β),mul_left_comm s (2*β)]
  linarith only [he,hf,hd.1]

def eps (d : ℝ) := d/10^12
def pad (d : ℝ) := d^2/10^8

theorem truncate (m : ℕ) (hG : Measurable G) (hg : Cap G (8/5) (7/5)) (hd : d ∈ Ioc 0 Real.pi)
    (ht : t ∈ Icc 0 (8/5)) (htd : t ≤ 2*d) (hβ : β ∈ Icc 0 t) {e : ℝ}
    (he : e ∈ Icc 0 (eps d)) :
    |block (8/5) G (test m d t β) - block (8/5) G (after e (test m d t β))| ≤ pad d := by
  have hh : 4*e ≤ d := by unfold eps at he; linarith [he.1,he.2]
  have hπ : e ∈ Icc 0 Real.pi := ⟨he.1,by linarith [he.1,hd.2]⟩
  rw [chop hG hg (test_int m _ _ _ ⟨hd.1.le,hd.2⟩) hπ,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 400*d) ?_).trans ?_
  · intro s hs
    rw [uIoc_of_le he.1] at hs
    exact prefix_col m hg hd ht htd hβ hs.1 (by linarith [hs.2])
  rw [sub_zero,abs_of_nonneg he.1]
  unfold pad
  have h := he.2
  unfold eps at h
  nlinarith [mul_le_mul_of_nonneg_left h hd.1.le]

#print axioms truncate
end
end VortexM2.Source
