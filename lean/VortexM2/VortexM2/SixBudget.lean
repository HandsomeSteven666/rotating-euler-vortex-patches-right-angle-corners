import VortexM2.SixFit

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

def weighted (f : ℝ → ℝ) (y : ℝ) := weight 6 y * f y
def area (f : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, weighted f y

structure Positive (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  sign : ∀ y ∈ Icc 0 roof, 0 ≤ f y

variable {f g : ℝ → ℝ}

theorem Positive.wi (hf : Positive f) (a b : ℝ) :
    IntervalIntegrable (weighted f) volume a b :=
  ((weight_cont _).mul hf.cont).intervalIntegrable _ _

theorem Positive.mono (hf : Positive f) (ha : 0 ≤ a) (hb : b ≤ roof) (h : a ≤ b) :
    area f a ≤ area f b := by
  have he : 0 ≤ ∫ y in a..b, weighted f y := by
    apply intervalIntegral.integral_nonneg h
    exact fun _ hy => mul_nonneg (Vertical.wpos _ _).le (hf.sign _
      ⟨ha.trans hy.1,hy.2.trans hb⟩)
  unfold area
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.wi 0 a) (hf.wi a b)]
  exact le_add_of_nonneg_right he

theorem Positive.lower (hf : Positive f) (ha : 0 ≤ a) (hx : x ∈ Icc a roof)
    (hi : IntervalIntegrable (gain g) volume 0 a)
    (h : ∀ {y}, y ∈ Icc 0 roof → g (coord y) ≤ f y) :
    (∫ y in (0:ℝ)..a, gain g y) ≤ area f x := by
  apply le_trans _ (hf.mono ha hx.2 hx.1)
  exact intervalIntegral.integral_mono_on ha hi (hf.wi 0 a) (fun _ hy =>
    mul_le_mul_of_nonneg_left (h ⟨hy.1,hy.2.trans (hx.1.trans hx.2)⟩) (Vertical.wpos _ _).le)

theorem Positive.upper (hf : Positive f) (hx : x ∈ Icc 0 roof)
    (hi : IntervalIntegrable (gain g) volume 0 roof)
    (h : ∀ {y}, y ∈ Icc 0 roof → f y ≤ g (coord y)) :
    area f x ≤ ∫ y in (0:ℝ)..roof, gain g y := by
  apply (hf.mono hx.1 le_rfl hx.2).trans
  exact intervalIntegral.integral_mono_on roof_pos.le (hf.wi 0 roof) hi
    (fun _ hy => mul_le_mul_of_nonneg_left (h hy) (Vertical.wpos _ _).le)

theorem wave_ok : Positive wave :=
  ⟨continuous_const.div (Real.continuous_cosh.comp (continuous_id'.sub continuous_const))
    (fun _ => (Real.cosh_pos _).ne'),fun _ _ => (sec_pos _).le⟩

theorem bend_ok : Positive bend :=
  ⟨wave_ok.cont.pow 2,fun _ _ => sq_nonneg _⟩

theorem crest_ok : Positive crest :=
  ⟨continuous_const.div (Real.continuous_cosh.comp (continuous_const.sub continuous_id'))
    (fun _ => (Real.cosh_pos _).ne'),fun _ _ => (sec_pos _).le⟩

theorem mark_ok : Positive mark := by
  have h : 0 ≤ shift := (by norm_num : (0:ℝ) ≤ 8536/10000).trans shifts.1
  exact ⟨continuous_const.mul (Real.continuous_sinh.div
    ((Real.continuous_cosh.sub continuous_const).pow 2) (fun _ => pow_ne_zero _ (Barrier.Npi _).ne')),
    fun _ hy => mul_nonneg h (div_nonneg (Real.sinh_nonneg_iff.mpr hy.1) (sq_nonneg _))⟩

theorem upper (hx : x ∈ Icc 0 roof) : area wave x ≤ 15/10 ∧ area crest x ≤ 74/100 :=
  ⟨(wave_ok.upper hx (intUpper _).1 (fun hy => (fitted hy).2.1)).trans valUpperR,
    (crest_ok.upper hx (intEnd _).1 crest_upper).trans valEndR⟩

theorem lower (hx : x ∈ Icc level roof) :
    80/100 ≤ area wave x ∧ 64/100 ≤ area bend x ∧ 11/100 ≤ area mark x :=
  ⟨valLowerT.trans (wave_ok.lower level_pos.le hx (intLower _).1 (fun hy => (fitted hy).1)),
   valSquareT.trans (bend_ok.lower level_pos.le hx (intSquare _).1 (fun hy => (fitted hy).2.2)),
   valMassT.trans (mark_ok.lower level_pos.le hx (intMass _).1 mark_lower)⟩

theorem large (hx : x ∈ Icc seam roof) :
    11/10 ≤ area wave x ∧ 104/100 ≤ area bend x ∧ 19/100 ≤ area mark x := by
  have ha := (level_pos.trans zones.1).le
  exact ⟨valLowerP.trans (wave_ok.lower ha hx (intLower _).1 (fun hy => (fitted hy).1)),
    valSquareP.trans (bend_ok.lower ha hx (intSquare _).1 (fun hy => (fitted hy).2.2)),
    valMassP.trans (mark_ok.lower ha hx (intMass _).1 mark_lower)⟩

#print axioms lower
#print axioms large

end
end VortexM2.Six
