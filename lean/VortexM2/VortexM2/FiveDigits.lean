import VortexM2.FiveInputs

open Set MeasureTheory Filter
namespace VortexM2.Five
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}

structure Digits where
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ

def digits : ℕ → Digits
  | 0 => ⟨0,0,0,0⟩
  | 1 => ⟨518609,180241,420329,693008⟩
  | 2 => ⟨83318,5032,66081,93866⟩
  | 3 => ⟨25947,272,20992,27046⟩
  | 4 => ⟨10968,20,9144,11084⟩
  | 5 => ⟨5565,2,4770,5560⟩
  | 6 => ⟨3188,0,2795,3173⟩
  | 7 => ⟨1990,0,1776,1978⟩
  | 8 => ⟨1324,0,1198,1315⟩
  | _ => ⟨0,0,0,0⟩

def unit (k : ℕ) : ℝ := k/1000000
abbrev tol : ℝ := 1/100000

def fits (k : ℕ) (a b h : ℚ) : Prop :=
  (k:ℚ)/1000000 - 1/100000 ≤ a/h ∧ b/h ≤ (k:ℚ)/1000000 + 1/100000

instance (k : ℕ) (a b h : ℚ) : Decidable (fits k a b h) := by unfold fits; infer_instance

def verify (n : ℕ) : Prop :=
  let dm := ((n:ℚ)-2/5)*n^2
  let dp := ((n:ℚ)+2/5)*n^2
  let l : ℚ := 6440364/10000000
  let h : ℚ := 6440365/10000000
  let u : ℚ := 3198190/10000000
  let v : ℚ := 3198191/10000000
  let g : ℚ := (1737739/10000000)^n
  let f : ℚ := (1737740/10000000)^n
  fits (digits n).a (l-(3328711/10000000)^n) (h-(3328710/10000000)^n) dm ∧
  fits (digits n).b (2*(l*g-(578444/10000000)^n)) (2*(h*f-(578443/10000000)^n)) dm ∧
  fits (digits n).c (l-v*f) (h-u*g) dp ∧
  fits (digits n).e (2*(u-h*f)) (2*(v-l*g)) dm

instance (n : ℕ) : Decidable (verify n) := by unfold verify; infer_instance

theorem verified (hn : 0 < n) (hu : n ≤ 8) : verify n := by
  have h : ∀ i : Fin 8, verify (i.val+1) := by decide +kernel
  simpa only [Nat.sub_add_cancel hn] using h ⟨n-1,by omega⟩

def Range (x : ℝ) (l u : ℚ) : Prop := (l:ℝ) ≤ x ∧ x ≤ (u:ℝ)
variable {a₀ a₁ b₀ b₁ g : ℚ}

theorem Range.pow (h : Range x a₀ a₁) (ha : 0 ≤ a₀) (n : ℕ) :
    Range (x^n) (a₀^n) (a₁^n) := by
  have hp : 0 ≤ (a₀:ℝ) := by exact_mod_cast ha
  unfold Range
  push_cast
  exact ⟨pow_le_pow_left₀ hp h.1 n,pow_le_pow_left₀ (hp.trans h.1) h.2 n⟩

theorem Range.mul (h : Range x a₀ a₁) (j : Range y b₀ b₁)
    (ha : 0 ≤ a₀) (hb : 0 ≤ b₀) : Range (x*y) (a₀*b₀) (a₁*b₁) := by
  have hp : 0 ≤ (a₀:ℝ) := by exact_mod_cast ha
  have hq : 0 ≤ (b₀:ℝ) := by exact_mod_cast hb
  unfold Range
  push_cast
  exact ⟨mul_le_mul h.1 j.1 hq (hp.trans h.1),mul_le_mul h.2 j.2 (hq.trans j.1)
    ((hp.trans h.1).trans h.2)⟩

theorem Range.sub (h : Range x a₀ a₁) (j : Range y b₀ b₁) :
    Range (x-y) (a₀-b₁) (a₁-b₀) := by
  unfold Range
  push_cast
  exact ⟨sub_le_sub h.1 j.2,sub_le_sub h.2 j.1⟩

theorem Range.twice (h : Range x a₀ a₁) : Range (2*x) (2*a₀) (2*a₁) := by
  unfold Range
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left h.1 two_pos.le,mul_le_mul_of_nonneg_left h.2 two_pos.le⟩

theorem Range.close {i : ℕ} (h : Range x a₀ a₁) (he : fits i a₀ a₁ g) (hg : 0 < (g:ℝ)) :
    |x/(g:ℝ)-unit i| ≤ tol := by
  have ha := Rat.cast_le (K := ℝ) |>.mpr he.1
  have hb := Rat.cast_le (K := ℝ) |>.mpr he.2
  push_cast at ha hb
  rw [abs_le,unit,tol]
  constructor
  · linarith only [ha,div_le_div_of_nonneg_right h.1 hg.le]
  linarith only [hb,div_le_div_of_nonneg_right h.2 hg.le]

end
end VortexM2.Five
