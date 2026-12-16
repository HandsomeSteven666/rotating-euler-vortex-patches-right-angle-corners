import VortexM2.ShelfWeight

open Set MeasureTheory Filter
namespace VortexM2.Shelf
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Axis

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem check2 : Wall.scan (Wall.mul (-1) Ceiling.poly) (-10695*Wall.tick) 430 20 = true :=
  by decide +kernel

set_option maxRecDepth 4096 in
theorem check4 : Wall.scan (Wall.mul (-1) Ceiling.poly) (-10900*Wall.tick) 80 4 = true :=
  by decide +kernel

theorem short2 (hs : s ∈ Ioc 0 Real.pi) {r : ℝ} (hr : 0 ≤ r)
    (h : 1-centerZ s*centerPolynomial oldCoefficients (centerZ s) ≤ r) :
    Scalar.old s ≤ r*s := by
  rw [Corner.value hs]
  have ha := Wall.qrange (Ioc_subset_Icc_self hs)
  linarith only [mul_le_mul_of_nonneg_left h ((half_pos hs.1).le.trans ha.1),
    mul_le_mul_of_nonneg_left ha.2 hr]

theorem target2 (hd : d ∈ Region 2) : Target d (Scalar.old d) := by
  have hx := phase hd
  have hz := z_bound hx (t:=-29) hd.2 (a:=43/2) (by norm_num)
    (by push_cast;linarith only [Real.log_two_gt_d9])
  have hp := Wall.upper check2 (l:=10695) (by decide) (by decide)
    (z:=centerZ d) ⟨hz.1,by norm_num; linarith only [hz.2]⟩
  norm_num at hp
  have he := (abs_le.mp (Ceiling.err (z:=centerZ d) ⟨hz.1,by linarith only [hz.2]⟩)).2
  refine ⟨tiny hd,Corner.short ⟨hd.1,by linarith only [(tiny hd).2]⟩,
    short2 hx (by norm_num) ?_⟩
  linarith only [hp,he,hz.2]

theorem near2 (hd : d ∈ Region 2) (hs : s ∈ Ioc 0 (2*d)) : Scalar.old s ≤ 11/10*s := by
  have hh : s ≤ (2:ℝ)^(-28:ℤ) := hs.2.trans ((mul_le_mul_of_nonneg_left hd.2 two_pos.le).trans
    (by norm_num [cutoff]))
  have hx : s ∈ Ioc 0 Real.pi := ⟨hs.1,by norm_num at hh;linarith only [hh,Real.pi_gt_three]⟩
  have hz := z_bound hx hh (a:=20) (by norm_num) (by push_cast;linarith only [Real.log_two_gt_d9])
  have hp := Wall.upper check4 (l:=10900) (by decide) (by decide)
    (z:=centerZ s) ⟨hz.1,by norm_num;linarith only [hz.2]⟩
  norm_num at hp
  have he := (abs_le.mp (Ceiling.err (z:=centerZ s) ⟨hz.1,by linarith only [hz.2]⟩)).2
  exact short2 hx (by norm_num) (by linarith only [hp,he,hz.2])

theorem near3 (hd : d ∈ Region 3) (hs : s ∈ Ioc 0 (2*d)) : Solo.F s ≤ 107/100*s := by
  have hh : s ≤ (2:ℝ)^(-19:ℤ) := hs.2.trans ((mul_le_mul_of_nonneg_left hd.2 two_pos.le).trans
    (by norm_num [cutoff]))
  have hx : s ∈ Ioc 0 Real.pi := ⟨hs.1,by norm_num at hh;linarith only [hh,Real.pi_gt_three]⟩
  have hz := z_bound hx hh (a:=14) (by norm_num) (by push_cast;linarith only [Real.log_two_gt_d9])
  have hp := weighted_abs_tail Low.c3 0 hz.1 (centerZ_range hx.1 hx.2).2
  rw [QPoly.eval_weightedCheb] at hp
  simp only [zero_add,centerPolynomial] at hp
  have hu : |centerPolynomial Low.c3 (centerZ s)| ≤ 3/5 :=
    hp.trans ((Rat.cast_le (K:=ℝ) |>.mpr (show (Low.c3.map abs).sum ≤ 3/5 from Low.c3_sum)).trans_eq
      (by norm_num))
  have he : 1-centerZ s*centerPolynomial Low.c3 (centerZ s) ≤ 107/100 := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hz.1,hz.2]
  have ha := Wall.qrange (Ioc_subset_Icc_self hx)
  change Low.graph Low.c3 0 s ≤ _
  rw [Arc.value _ (Ioc_subset_Icc_self hx)]
  linarith only [mul_le_mul_of_nonneg_left he ((half_pos hs.1).le.trans ha.1),ha.2]

theorem target3 (hd : d ∈ Region 3) : Target d (Solo.F d) :=
  ⟨tiny hd,(source3 _ (phase hd)).short (by linarith only [(tiny hd).2]),
    near3 hd ⟨hd.1,by linarith only [hd.1]⟩⟩

end
end VortexM2.Shelf
