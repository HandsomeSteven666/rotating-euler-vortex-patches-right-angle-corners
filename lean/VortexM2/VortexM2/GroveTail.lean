import VortexM2.TwigModels

open Set MeasureTheory Filter
namespace VortexM2.Grove
noncomputable section
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog
open Twig (weight monotone base)
def tol (n : ℕ) := weight n/2^60

theorem tol_pos (n : ℕ) : 0 < tol n := div_pos (Twig.weight_pos n) (by norm_num)

theorem remove (hn : 10 ≤ n) :
    (3:ℝ)*(2/5)^(n+1) ≤ n*(tol n*128) := by
  have he : (10:ℝ) ≤ n := by exact_mod_cast hn
  have ht : tol 10 ≤ tol n := div_le_div_of_nonneg_right (monotone hn) (by norm_num)
  have hu := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/5) (by norm_num)
    (Nat.add_le_add_right hn 1)
  have hc := mul_le_mul he (mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 128))
    (mul_nonneg (tol_pos _).le (by norm_num)) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3)).trans
    (le_trans (by norm_num [tol,weight,base]) hc)

theorem omit_high (hm : m ∈ Icc 2 3) (hf : Measurable F)
    (hh : h ∈ Ioc 0 Real.pi) (hn : 10 ≤ n) :
    |moment m F h (n+1)| ≤ weight n*(h*128/2^60) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply le_of_mul_le_mul_left _ hp
  exact (Twig.bound hm hf hh n).trans
    ((mul_le_mul_of_nonneg_right (remove hn) hh.1.le).trans_eq (by unfold tol;ring))

def approx (m : ℕ) (h : ℝ) : ℕ → ℝ
  | 0 => Sap.zero m h
  | n+1 => if n < 10 then h*Sap.bank m n h else 0

def Tested (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ n < 10, Sap.Chain m F n (tol n) (Sap.bank m n) Sap.floorAngle

theorem accurate (hm : m ∈ Icc 2 3) (hf : Measurable F)
    (hh : h ∈ Icc Sap.floorAngle Real.pi) (ht : Tested m F) (n : ℕ) :
    |moment m F h (n+1)-approx m h (n+1)| ≤ weight n*(h*128/2^60) := by
  rw [approx]
  split
  next hn =>
    exact ((ht n hn).approx (le_trans (by decide) hm.1) hf (tol_pos n).le hh).trans_eq
      (by unfold tol;ring)
  next hn =>
    rw [sub_zero]
    exact omit_high hm hf ⟨Sap.floor_pos.trans_le hh.1,hh.2⟩ (le_of_not_gt hn)

def longValue (m : ℕ) (F : ℝ → ℝ) (d : ℝ) :=
  if 96*d < Real.pi then
    (m:ℝ)/d^2 * combine (width m (96*d)) (mfoldPolarPoint m d (F d))
      (approx m (96*d)) 24
  else 0

theorem long_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hc : Tested m F) (hd : d ∈ Ioc 0 Real.pi)
    (hl : Sap.floorAngle ≤ 96*d) :
    |long m 24 F d - longValue m F d| ≤ 8/10^13 := by
  rw [longValue]
  split
  next hh =>
    have hv := hd.1
    have he := Twig.site hm.1 hv hh.le ⟨(hg.cap d hd).1,Atlas.graph_bound ht hg hd⟩
    have hx := accurate hm hg.meas ⟨hl,hh.le⟩ hc
    have hz : moment m F (96*d) 0 = approx m (96*d) 0 := by
      rw [approx,Sap.moment_zero hm.1 ⟨by positivity,hh.le⟩]
    have hb := he.change (by positivity) hx hz 24
    have hp : 0 < m := lt_of_lt_of_le (by decide) hm.1
    rw [long,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)/d^2)]
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    calc
      (m:ℝ)/d^2*(3*((24:ℕ)+1:ℝ)*(d/m)*(96*d*128/2^60)) = 921600/2^60 := by
        push_cast
        field_simp
        ring
      _ ≤ _ := by norm_num
  next hh =>
    rw [long_end _ _ _ (le_of_not_gt hh),sub_self,abs_zero]
    positivity

end
end VortexM2.Grove
