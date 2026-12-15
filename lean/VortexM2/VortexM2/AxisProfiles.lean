import VortexM2.AxisMass
import VortexM2.CornerBounds
import VortexM2.SoloMoment

open Set MeasureTheory Filter
namespace VortexM2.Axis
noncomputable section
open Sector
variable {d s y t x z u a b v : ℝ} {F : ℝ → ℝ} {m : ℕ}

abbrev Zone := Ioc 0 (Corner.stop/2)

theorem half_zone (hd : d ∈ Zone) : d ∈ Corner.Zone :=
  ⟨hd.1,by linarith only [hd.1,hd.2]⟩

theorem source2 (s : ℝ) (hs : s ∈ Ioc 0 Real.pi) : Source 2 s (Scalar.old s) := by
  have hl := (Wall.qrange (Ioc_subset_Icc_self hs)).1.trans (Corner.low hs)
  refine ⟨hs,⟨by linarith only [hl,hs.1],(Corner.size hs).2.1⟩,fun h => Corner.short ⟨hs.1,h⟩,?_⟩
  norm_num
  linarith only [hl,hs.1]

theorem source3 (s : ℝ) (hs : s ∈ Ioc 0 Real.pi) : Source 3 s (Solo.F s) := by
  obtain ⟨_,_,hl,hu⟩ := Arc.box Arc.shape3 hs
  refine ⟨hs,⟨hl,by change Low.graph Low.c3 0 s ≤ _; linarith only [hu,hs.1]⟩,?_,?_⟩
  · intro h
    change _ ≤ Low.graph Low.c3 0 s
    linarith only [Arc.short Arc.shape3 ⟨hs.1,h⟩,hs.1]
  change _ ≤ 2/((3:ℕ):ℝ)*Low.graph Low.c3 0 s
  push_cast
  linarith only [hl,hs.1]

theorem crest (hd : d ∈ Corner.Zone) : Target d (Solo.F d) := by
  have hx := Arc.phase (Corner.inner hd)
  have hz := (centerZ_range hx.1 hx.2)
  have hw : centerZ d ≤ 1/45 := by
    have ha := (Wall.arg hx).2.trans (by linarith [hd.1] : (2:ℝ)/3*d ≤ d)
    have hb := (Real.log_le_log (Wall.arg hx).1 ha).trans (Corner.log_d hd)
    rw [centerZ,if_neg hd.1.ne',← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hp := weighted_abs_tail Low.c3 0 hz.1.le hz.2
  rw [QPoly.eval_weightedCheb] at hp
  simp only [zero_add,centerPolynomial] at hp
  have hu : |centerPolynomial Low.c3 (centerZ d)| ≤ 3/5 :=
    hp.trans ((Rat.cast_le (K:=ℝ) |>.mpr (show (Low.c3.map abs).sum ≤ 3/5 from Low.c3_sum)).trans_eq
      (by norm_num))
  have he : 1-centerZ d*centerPolynomial Low.c3 (centerZ d) ≤ 107/100 := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hz.1.le,hw]
  have ha := Wall.qrange (Ioc_subset_Icc_self hx)
  refine ⟨⟨hd.1,Corner.small hd⟩,(source3 _ hx).short (by linarith [Corner.small hd]),?_⟩
  change Low.graph Low.c3 0 d ≤ _
  rw [Arc.value _ (Ioc_subset_Icc_self hx)]
  linarith only [mul_le_mul_of_nonneg_left he ((half_pos hd.1).le.trans ha.1),ha.2]

theorem direct2 (hd : d ∈ Zone) (hi : Clip.SourceInt 2 Scalar.old d) :
    direct 2 Scalar.old d ≤ (37+17/100*endpointWeight d)*d^2 := by
  have hx := half_zone hd
  refine direct_bound (by decide) hi ⟨⟨hd.1,Corner.small hx⟩,Corner.target hx⟩ source2 ?_
  intro s hs
  have hu : s ∈ Corner.Zone := ⟨hs.1,by linarith only [hs.2,hd.2]⟩
  linarith only [(Corner.target hu).2,hs.1]

theorem direct3 (hd : d ∈ Zone) (hi : Clip.SourceInt 3 Solo.F d) :
    direct 3 Solo.F d ≤ (37+17/100*endpointWeight d)*d^2 := by
  refine direct_bound (by decide) hi (crest (half_zone hd)) source3 ?_
  intro s hs
  have hu : s ∈ Corner.Zone := ⟨hs.1,by linarith only [hs.2,hd.2]⟩
  linarith only [(crest hu).ht.2,hs.1]

end
end VortexM2.Axis
