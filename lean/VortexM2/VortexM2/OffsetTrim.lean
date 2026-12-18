import VortexM2.OffsetOrigin

open Set MeasureTheory Filter
namespace VortexM2.Offset
noncomputable section
open Sector Exchange
variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ} {F P C : ℝ → ℝ}

variable {G : ℝ → ℝ}

/-- On the omitted interval the linear majorants have exactly integrable errors. -/
theorem near_mass (h : Near m G z) (hg : ContinuousOn G (Icc 0 Real.pi)) :
    |mass G - (beginAt m*z + ∫ t in beginAt m..Real.pi, G t)| ≤ 32*(beginAt m)^2 := by
  have hr := (range_begin m).1
  have ht : Table (fun t l k => G t ∈ Icc l k) 0 (beginAt m)
      (amount z (-64) 0 (beginAt m)) (amount z 64 0 (beginAt m)) := by
    apply Table.leaf hr.1.le
    intro t hx
    have hv := abs_le.mp (h t hx)
    rw [line,line]
    constructor <;> linarith only [hv.1,hv.2]
  have hi : Integrable G phaseMeasure := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : IntervalIntegrable G volume (beginAt m) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2]
    exact IntegrableOn.mono_set hi (Ioc_subset_Ioc hr.1.le le_rfl)
  obtain ⟨hh,hv⟩ := ht.sound le_rfl hr.2 hi.aestronglyMeasurable
    (Eventually.of_forall fun _ _ _ hx => hx)
  rw [mass,phaseMeasure,← intervalIntegral.integral_of_le Real.pi_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals hh hn,add_sub_add_right_eq_sub,abs_le]
  simp only [mem_Icc,amount] at hv
  constructor <;> linarith only [hv.1,hv.2]

def Sample (m : ℕ) (G : ℝ → ℝ) (z a ε : ℝ) :=
  |(beginAt m*z + ∫ t in beginAt m..Real.pi, G t)-a| ≤ ε

theorem Sample.close (ha : Sample m G z a ε) (h : Near m G z) (hg : ContinuousOn G (Icc 0 Real.pi))
    (he : 32*(beginAt m)^2+ε ≤ δ) : |mass G-a| ≤ δ :=
  (abs_sub_le _ _ _).trans ((add_le_add (near_mass h hg) ha).trans he)

open Margin (w)

def Common (m : ℕ) (F : ℝ → ℝ) (a b ε : ℝ) :=
  Sample m (w m F) 1 a ε ∧ Sample m (radial m F) (initialLog m) b ε

def Pair (m : ℕ) (F P : ℝ → ℝ) (a b ε : ℝ) :=
  Sample m (fun t => P t*F t) 0 a ε ∧ Sample m (fun t => P t*vertical m F t) 0 b ε

theorem Common.close (ha : Common m F a b ε) (h : Prism.Order m F) (hf : Continuous F)
    (he : 32*(beginAt m)^2+ε ≤ δ) :
    |mass (w m F)-a| ≤ δ ∧ |mass (radial m F)-b| ≤ δ :=
  ⟨ha.1.close (near_weight h) ((weight_cont m).comp hf).continuousOn he,
    ha.2.close (near_radial h) (radial_cont m hf).continuousOn he⟩

theorem Pair.close (ha : Pair m F P a b ε) (h : Prism.Order m F) (hf : Continuous F)
    (hp : ContinuousOn P (Icc 0 Real.pi)) (hc : ∀ t ∈ Ioc 0 (beginAt m), |P t| ≤ 10)
    (he : 32*(beginAt m)^2+ε ≤ δ) :
    |moment P F-a| ≤ δ ∧ |moment P (vertical m F)-b| ≤ δ :=
  ⟨ha.1.close (near_pair h hc).1 (hp.mul hf.continuousOn) he,
    ha.2.close (near_pair h hc).2 (hp.mul (vertical_cont m hf).continuousOn) he⟩

def Samples2 : Prop :=
  Common 2 Scalar.old bankTwo.W bankTwo.J (1/2^34) ∧
    ∀ j < 8, Pair 2 Scalar.old (basis j) (bankTwo.B j) (bankTwo.H j) (1/2^44)

def Samples3 : Prop :=
  Common 3 Solo.F bankThree.W bankThree.J (1/2^20) ∧
    Pair 3 Solo.F Solo.ratio bankThree.B bankThree.H (1/2^20)

theorem Samples2.checked (h : Samples2) : bankTwo.Checked := by
  have hf := clampedCandidate_continuous oldCoefficients
  obtain ⟨hw,hj⟩ := h.1.close Prism.two hf (δ:=1/2^33) (by norm_num [beginAt])
  have he (j) (hj : j < 8) := (h.2 j hj).close Prism.two hf (basis_cont j)
    (fun _ ht => basis_cap j ht) (δ:=1/2^43) (by norm_num [beginAt])
  exact ⟨hw,hj,fun j hj => (he j hj).1,fun j hj => (he j hj).2⟩

theorem Samples3.checked (h : Samples3) : Checked3 bankThree := by
  have hf := Solo.profile_F.cont
  have he : 32*(beginAt 3)^2+1/2^20 ≤ 1/2^19 := by norm_num [beginAt]
  obtain ⟨hw,hj⟩ := h.1.close Prism.three hf he
  exact ⟨hw,hj,h.2.close Prism.three hf solo_cont (fun _ ht => Prism.solo_ratio (phase ht)) he⟩

end
end VortexM2.Offset
