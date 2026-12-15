import VortexM2.FiveDigits

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

def A (n : ℕ) := moment 0 level level n / (n:ℝ)^2
def B (n : ℕ) := 2 * moment 0 level roof n / (n:ℝ)^2
def C (n : ℕ) := moment level roof level n / (n:ℝ)^2
def E (n : ℕ) := 2 * moment level roof roof n / (n:ℝ)^2

def Close (n : ℕ) : Prop :=
  |A n - unit (digits n).a| ≤ tol ∧ |B n - unit (digits n).b| ≤ tol ∧
  |C n - unit (digits n).c| ≤ tol ∧ |E n - unit (digits n).e| ≤ tol

theorem coefficients (hn : 0 < n) (hu : n ≤ 8) : Close n := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < (n:ℝ)-rate := by norm_num [rate]; linarith
  have hq : (0:ℝ) < n := zero_lt_one.trans_le hp
  have hs : 0 < (n:ℝ)+rate := by norm_num [rate]; positivity
  have hi : Range (weight 5 level) (6440364/10000000) (6440365/10000000) := by
    unfold Range; push_cast; exact wT
  have hj : Range (weight 5 roof) (3198190/10000000) (3198191/10000000) := by
    unfold Range; push_cast; exact wR
  have ht : Range (rho level) (3328710/10000000) (3328711/10000000) := by
    unfold Range; push_cast; exact rhoT
  have hr : Range (rho roof) (578443/10000000) (578444/10000000) := by
    unfold Range; push_cast; exact rhoR
  have hg : Range (rho (roof-level)) (1737739/10000000) (1737740/10000000) := by
    unfold Range; push_cast; exact rhoG
  have h₁ := ht.pow (by norm_num) n
  have h₂ := hr.pow (by norm_num) n
  have h₃ := hg.pow (by norm_num) n
  have h₄ := hi.mul h₃ (by norm_num) (by positivity)
  have h₅ := hj.mul h₃ (by norm_num) (by positivity)
  obtain ⟨ha,hb,hc,he⟩ := verified hn hu
  have hdm : 0 < (↑(((n:ℚ)-2/5)*n^2 : ℚ) : ℝ) := by push_cast; apply mul_pos _ (sq_pos_of_pos hq);exact hm
  have hdp : 0 < (↑(((n:ℚ)+2/5)*n^2 : ℚ) : ℝ) := by push_cast; positivity
  have hA := (hi.sub h₁).close ha hdm
  have hB := ((h₄.sub h₂).twice).close hb hdm
  have hC := (hi.sub h₅).close hc hdp
  have hE := ((hj.sub h₄).twice).close he hdm
  push_cast at hA hB hC hE
  have leftRule {l u t : ℝ} (h : l ≤ u) (ht : u ≤ t) :
      moment l u t n = (weight 5 u * rho (t-u)^n-weight 5 l * rho (t-l)^n)/(n-rate) := by
    have h' := moment_eq (k := rate) (n := n) h
      (by simpa only [one_mul] using hm.ne') (before ht)
    rw [one_mul,decay,decay,abs_of_nonneg (sub_nonneg.mpr ht),
      abs_of_nonneg (sub_nonneg.mpr (h.trans ht))] at h'
    exact h'
  have rightRule : moment level roof level n =
      (weight 5 level - weight 5 roof * rho (roof-level)^n)/(n+rate) := by
    have hid : (-1:ℝ)*n-rate = -((n:ℝ)+rate) := by ring
    have h' := moment_eq (c := -1) (k := rate) (n := n) inside.2.le
      (by rw [hid];exact neg_ne_zero.mpr hs.ne') (beyond le_rfl)
    rw [hid,div_neg,decay,decay,sub_self,
      abs_zero,neg_zero,Real.exp_zero,one_pow,mul_one,abs_of_nonpos (sub_nonpos.mpr inside.2.le),
      neg_sub level roof] at h'
    unfold moment mass
    rw [show (fun y => weight 5 y * decay (level-y)^n) =
      fun y => Real.exp (-rate*y) * decay (level-y)^n by rfl,h']
    unfold weight rho rate
    ring
  have h0 : rho 0 = 1 := by simp [rho]
  have hw : weight 5 0 = 1 := by simp [weight]
  unfold Close A B C E
  rw [leftRule inside.1.le le_rfl,leftRule inside.1.le inside.2.le,rightRule,
    leftRule inside.2.le le_rfl]
  simp only [sub_self,sub_zero,h0,hw,one_pow,one_mul,mul_one,← mul_div_assoc (2:ℝ),div_div_eq_mul_div]
  norm_num [rate] at hA hB hC hE ⊢
  have hd (a b c : ℝ) : a/b/c = a/(b*c) := by ring
  simp only [hd] at hA hB hC hE ⊢
  exact ⟨hA,hB,hC,hE⟩

end
end VortexM2.Five
