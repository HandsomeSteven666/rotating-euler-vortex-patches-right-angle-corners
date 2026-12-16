import VortexM2.BoundaryLogTurn

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {A : Wall.Poly} {Z X Y : ℂ} {M : ℝ} {f g₁ : ℂ → ℂ}


theorem turn_size (hm : 2 ≤ m) (k : ℕ) (hy : -6 ≤ X.im+Y.re) :
    ‖turn m k X Y‖ ≤ 27 := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [turn_split,norm_mul,polarUnit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,Primitive.rad,
    abs_of_pos (Real.exp_pos _)]
  have he : -((X.im+Y.re)/m) ≤ (3:ℝ) := by
    rw [neg_le,le_div_iff₀ (two_pos.trans_le hp)]
    linarith only [hp,hy]
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Atlas.exp_one 3).trans (by norm_num)

theorem turn_clear (hm : m ∈ Icc 2 3) (hd : 0 < d) (k : ℕ)
    (hx : Away (pad (d/2)) (X.re-Y.im)) (hy : X.im+Y.re ≤ 5*Real.pi) :
    Clear (d/2/2^100) (1-turn m k X Y) := by
  rw [turn_split,← center]
  simpa only [Complex.ofReal_one] using center_clear hm (half_pos hd) hy hx zero_le_one k

theorem log_safe (hz : Clear (1/2^301) z) (hh : ‖z‖ ≤ 28) :
    z ∈ Complex.slitPlane ∧ ‖Complex.log z‖ ≤ 320 := by
  have hp : 0 < (1:ℝ)/2^301 := by positivity
  refine ⟨hz.slit (by rw [sub_self,norm_zero];exact hp),?_⟩
  have hl := Real.log_le_log hp hz.norm_le
  rw [Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hg := Real.log_le_sub_one_of_pos (hp.trans_le hz.norm_le)
  have he : |Real.log ‖z‖| ≤ 316 := by
    rw [abs_le]
    constructor <;> linarith only [hl,Real.log_two_lt_d9,hg,hh]
  exact (Hol.log_bound z he).trans (by norm_num)

theorem turn_safe (hm : m ∈ Icc 2 3) (hd : 1/2^300 ≤ d/2^100) (k : ℕ)
    (hx : Away (pad (d/2)) (X.re-Y.im)) (hy : X.im+Y.re ∈ Icc (-6) (5*Real.pi)) :
    1-turn m k X Y ∈ Complex.slitPlane ∧ ‖Complex.log (1-turn m k X Y)‖ ≤ 320 := by
  have hp : 0 < d := by linarith only [hd]
  have hc := turn_clear hm hp k hx hy.2
  refine log_safe (fun a ha => le_trans ?_ (hc a ha)) ((norm_sub_le _ _).trans ?_)
  · linarith only [hd]
  rw [norm_one]
  linarith only [turn_size hm.1 k hy.1]

end
end VortexM2.BoundaryLog
