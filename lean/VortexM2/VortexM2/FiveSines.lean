import VortexM2.FivePitch

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

/-- Forty-eight signed sine values, offset by 10^9 in 32-bit fields. -/
def packed : ℕ := 487944000568403551614501741337735628717161472686360184020286538581563320031140754098787396148161460397745363993540048046870327268644310472690955465580286987942028359190652380689321888741638601357664588475400952153556331316261260632053213960081441137326345071833005866921062256027220878289942555908852407059863647698448026888824426840431626365596344160891384920487102687661487140960912602039718063779233640687041095503604776564603401767657292106313112090022955520

def sample (i : ℕ) : ℤ :=
  (((packed >>> (32*(i%48))) % 4294967296 : ℕ) : ℤ) - 1000000000

def stepOK (s c t u : ℤ) : Prop :=
  |s*991444861 + c*130526192 - 1000000000*t| ≤ 2000000000 ∧
  |c*991444861 - s*130526192 - 1000000000*u| ≤ 2000000000

instance (s c t u : ℤ) : Decidable (stepOK s c t u) := by unfold stepOK; infer_instance

theorem steps (i : ℕ) (hi : i < 48) :
    stepOK (sample i) (sample (i+12)) (sample (i+1)) (sample (i+1+12)) := by
  have h : ∀ j : Fin 48, stepOK (sample j.val) (sample (j.val+12))
      (sample (j.val+1)) (sample (j.val+1+12)) := by decide +kernel
  exact h ⟨i,hi⟩

theorem step_bounds {s c t u : ℤ} (h : stepOK s c t u) :
    |(s:ℝ)*cosine + (c:ℝ)*sine - t| ≤ 2 ∧ |(c:ℝ)*cosine - (s:ℝ)*sine - u| ≤ 2 := by
  have ha : |(s:ℝ)*991444861 + c*130526192 - 1000000000*t| ≤ 2000000000 := by
    exact_mod_cast h.1
  have hb : |(c:ℝ)*991444861 - s*130526192 - 1000000000*u| ≤ 2000000000 := by
    exact_mod_cast h.2
  simp only [abs_le,cosine,sine,scale] at ha hb ⊢
  exact ⟨⟨by linarith only [ha.1],by linarith only [ha.2]⟩,
    ⟨by linarith only [hb.1],by linarith only [hb.2]⟩⟩

def budget (i : ℕ) : ℝ := 32*((9/8)^i-1)

theorem budget_step (i : ℕ) : 9/8*budget i + 4 = budget (i+1) := by
  unfold budget
  rw [pow_succ]
  ring

theorem budget_max (hi : n ≤ 48) : budget n ≤ 20000 := by
  have hb := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9/8) hi
  unfold budget
  linarith only [hb]

theorem combine {h : ℝ} (hu : |u| ≤ 1) (hz : |z| ≤ 1)
    (hs : |scale*u-a| ≤ h) (hc : |scale*z-b| ≤ h) (hp : |a*cosine+b*sine-c| ≤ 2) :
    |scale*(u*Real.cos pitch+z*Real.sin pitch)-c| ≤ 9/8*h+4 := by
  have h0 := (abs_nonneg _).trans hs
  have e {x v : ℝ} (hx : |x| ≤ 1) (hv : |v| ≤ 1/scale) : |scale*x*v| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num [scale] : 0 < scale)]
    exact (mul_le_mul (mul_le_of_le_one_right (by norm_num [scale]) hx)
      hv (abs_nonneg _) (by norm_num [scale])).trans (by norm_num [scale])
  have h1 := abs_le.mp (e hu pitch_angles.1)
  have h2 := abs_le.mp (e hz pitch_angles.2)
  rw [abs_le] at hs hc hp ⊢
  simp only [cosine,sine,scale] at hs hc hp h1 h2 ⊢
  constructor <;> linarith only [h0,h1.1,h1.2,h2.1,h2.2,hs.1,hs.2,hc.1,hc.2,hp.1,hp.2]

end
end VortexM2.Five
