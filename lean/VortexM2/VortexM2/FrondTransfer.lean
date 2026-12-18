import VortexM2.FrondVerified

open Filter
namespace VortexM2.Frond
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (prod mass mass_pos)
open Disk (value)
open Mask (pack radix)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Set
open BoundaryLog (width modes)
open Sap (knot)
open Primitive (rad)

theorem perturb (ha : ‖X‖ = 1) (hb : ‖Y‖ ≤ 2/5)
    (hc : ‖X-U‖ ≤ 1/2^70) (hd : ‖Y-V‖ ≤ 1/2^70) (hn : n < 10) :
    ‖X*Y^(n+1)-U*V^(n+1)‖ ≤ 11/2^70 := by
  have hv : ‖V‖ ≤ 1 := by
    have hh := norm_sub_le_norm_sub_add_norm_sub V Y 0
    rw [sub_zero,sub_zero,norm_sub_rev V Y] at hh
    linarith only [hd,hb,hh]
  have he := norm_pow_difference_le (le_refl 1) (hb.trans (by norm_num)) hv (n+1)
  rw [one_pow,mul_one] at he
  have hp : ((n+1:ℕ):ℝ) ≤ 10 := by exact_mod_cast (show n+1 ≤ 10 by omega)
  have hh := he.trans (mul_le_mul hp hd (norm_nonneg _) (by norm_num))
  have hi : ‖V^(n+1)‖ ≤ 1 := by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hv
  rw [show X*Y^(n+1)-U*V^(n+1) = X*(Y^(n+1)-V^(n+1)) + (X-U)*V^(n+1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,ha,one_mul]
  exact (add_le_add hh (mul_le_mul hc hi (norm_nonneg _) (by norm_num))).trans (by norm_num)

def turn (m j : ℕ) (t : ℝ) := polarUnit (Orbit.angle m j (Mask.angle t))

def unitPole (m j : ℕ) (F : ℝ → ℝ) (t : ℝ) :=
  BoundaryLog.pole (width m (Mask.angle t)) (turn m j t) (rad m (F (Mask.angle t)))

def Test (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ i < 10, ∀ t ∈ Icc (knot i) (knot (i+1)), ∀ j < m,
    ‖(turn m j t)^2 - center (data m i) j (position i t)‖ ≤ 1/2^70 ∧
    ‖unitPole m j F t - pole (data m i) j (position i t)‖ ≤ 1/2^70

theorem error (hm : m ∈ Icc 2 3) (he : Test m F) (hi : i < 10) (hn : n < 10)
    (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |Mask.force m F n t-trace (data m i) m n (position i t)| ≤ 1/2^64 := by
  have hh : t ∈ Icc (0:ℝ) 128 := by
    have hl := (Sap.knot_mono.monotone (Nat.zero_le i)).trans ht.1
    have hr := ht.2.trans (Sap.knot_mono.monotone (show i+1 ≤ 10 by omega))
    norm_num [knot] at hl hr
    exact ⟨hl,hr⟩
  have ha := Mask.near hh
  have hd : Mask.angle t ∈ Ioc 0 Real.pi := ⟨ha.pos,ha.le.trans ha.domain.2⟩
  have h (j : ℕ) (hj : j ∈ Finset.range m) :
      |((turn m j t)^2*unitPole m j F t^(n+1)).re -
        (mode (data m i) j n (position i t)).re| ≤ 11/2^70 := by
    have hk := Finset.mem_range.mp hj
    obtain ⟨hu,hv⟩ := he i hi t ht j hk
    have hp : ‖unitPole m j F t‖ ≤ 2/5 :=
      Sap.pole_bound hm.1 hk hd (Real.exp_pos _).le
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans
      (perturb (by rw [norm_pow,turn,polarUnit_norm,one_pow]) hp hu hv hn)
  rw [Mask.force,modes,trace,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hh' : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  linarith only [hh']

theorem transfer (hm : m ∈ Icc 2 3) (he : Test m F) : Mask.Test m F := by
  intro i hi t ht n hn
  have hh : (8:ℝ)^n ≤ Twig.weight n := by
    have hp : (8:ℝ)^n ≤ Twig.base^n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num [Twig.base]) n
    exact hp.trans (le_mul_of_one_le_left (pow_nonneg Twig.base_pos.le _)
      (by linarith only [Nat.cast_nonneg (α:=ℝ) n]))
  have hu : (1:ℝ) ≤ 8^n := one_le_pow₀ (by norm_num)
  refine (abs_sub_le _ _ _).trans ((add_le_add (error hm he hi hn ht)
    (verified hm hi hn ht)).trans ?_)
  unfold Grove.tol
  linarith only [hh,hu]

end
end VortexM2.Frond
