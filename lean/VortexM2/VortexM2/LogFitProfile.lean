import VortexM2.LogFitInput

open Set MeasureTheory Filter
namespace VortexM2.LogFit
noncomputable section
open Finset
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {i : Fin 32} {k n a' b' : ℕ}
open Fine (scale scale_pos)
open Block
open Window (gap node)
variable {c : Block}
open Bridge (R)
open Bridge (Frame shift P2 P3)
variable {j : ℕ} {P G : ℝ → ℝ} {Y : ℝ}

theorem q_lip (hg : Frame P G Y) (hl : Flat.Lip P)
    (hx : x ∈ Ioc (0:ℝ) (1/80)) (hy : y ∈ Ioc (0:ℝ) (1/80)) :
    |mellinQ P x - mellinQ P y| ≤ 4*|x-y| := by
  have hh := hl y ⟨hy.1,hy.2.trans_lt (by norm_num)⟩ x ⟨hx.1,hx.2.trans_lt (by norm_num)⟩
  have ha := mul_le_mul_of_nonneg_left (hg.bound x ⟨hx.1.le,hx.2.trans (by norm_num)⟩)
    (abs_nonneg (x-y))
  have hb := mul_le_mul (show |y| ≤ 1/80 by rw [abs_of_pos hy.1]; exact hy.2) hh
    (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at ha hb
  rw [show mellinQ P x - mellinQ P y = -((x-y)*P x + y*(P x - P y)) by
    unfold mellinQ; ring, abs_neg]
  exact (abs_add_le _ _).trans ((add_le_add ha hb).trans (by linarith only [abs_nonneg (x-y)]))

theorem profile_error (hg : Frame P G Y) (hl : Flat.Lip P)
    (hj : j < 176) (hk : k < count c) (i : Fin 32) :
    |Flat.profile P (zeta j) (point c k i) - mellinQ P (sample j c k i)| ≤ 1/2^377 := by
  have hv := (safe (zeta_mem hj) ((log_top hk i).trans (by norm_num))).2
  exact (q_lip hg hl hv (sample_mem hj hk i)).trans
    ((mul_le_mul_of_nonneg_left (input_error hj hk i) (by norm_num)).trans (by norm_num))

theorem center_error (hg : Frame P G Y) (hl : Flat.Lip P) (hj : j < 176) :
    |mellinQ P (zeta j) - mellinQ P (Fine.param j)| ≤ 1/2^382 := by
  have ht : (1:ℝ)/127 ≤ 1/80 := by norm_num
  exact (q_lip hg hl ⟨(zeta_mem hj).1, (zeta_mem hj).2.trans ht⟩
    ⟨(param_mem hj).1, (param_mem hj).2.trans ht⟩).trans
    ((mul_le_mul_of_nonneg_left (zeta_error hj) (by norm_num)).trans (by norm_num))

theorem both (hj : j < 176) (hk : k < count c) (i : Fin 32) :
    |Flat.profile P2 (zeta j) (point c k i) - mellinQ P2 (sample j c k i)| ≤ 1/2^377 ∧
    |Flat.profile P3 (zeta j) (point c k i) - mellinQ P3 (sample j c k i)| ≤ 1/2^377 :=
  ⟨profile_error Bridge.frame2 Flat.lip2 hj hk i, profile_error Bridge.frame3 Flat.lip3 hj hk i⟩

end
end VortexM2.LogFit
