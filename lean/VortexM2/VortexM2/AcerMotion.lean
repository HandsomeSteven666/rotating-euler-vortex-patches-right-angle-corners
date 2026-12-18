import VortexM2.AcerInverse

open Filter Set
namespace VortexM2.Acer
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Aspen (linear)
open BoundaryLog (Small ratio series piece)
open Lens (root)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}

structure Model (ω V Q : ℂ) (h : ℝ) : Prop where
  unit : ‖ω‖ = 1
  side : ω.re ≤ 0
  size : ‖V‖ ≤ 2
  approx : ‖V-linear 1‖ ≤ 2/9
  step : h ∈ Icc 0 (1/10^6)
  eq : denom ω h V * Q = 1
  cap : ‖Q‖ ≤ 1

variable {Q : ℂ}

theorem Model.start (v : Model ω V Q h) : ‖initial ω‖ ≤ 3/4 :=
  initial_bound v.unit v.side

theorem Model.delta (v : Model ω V Q h) :
    Q-initial ω = -(h:ℂ)*conj ω*V*Q*initial ω := by
  have hd := v.eq
  rw [denom] at hd
  linear_combination initial ω * hd - Q * (initial_eq v.unit v.side)

theorem Model.displacement (v : Model ω V Q h) : ‖Q-initial ω‖ ≤ 2*h := by
  rw [v.delta,norm_mul,norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg v.step.1,Complex.norm_conj,v.unit,mul_one]
  have hh := v.step.1
  exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left v.size hh) v.cap
    (norm_nonneg _) (by positivity)) v.start (norm_nonneg _) (by positivity)).trans
    (by linarith only [hh])

theorem Model.affine (v : Model ω V Q h) :
    ‖Q-initial ω-(h:ℂ)*velocity ω‖ ≤ 126/1000*h := by
  rw [v.delta,velocity,show ∀ R : ℂ,
    -(h:ℂ)*conj ω*V*Q*R-(h:ℂ)* -(conj ω*linear 1*R^2) =
    -(h:ℂ)*conj ω*((V-linear 1)*R^2+V*(Q-R)*R) by intros;ring]
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg v.step.1,Complex.norm_conj,v.unit,mul_one,mul_comm (126/1000:ℝ)]
  apply mul_le_mul_of_nonneg_left _ v.step.1
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,norm_mul,norm_mul]
  have ht := v.displacement.trans (mul_le_mul_of_nonneg_left v.step.2 (by norm_num))
  exact (add_le_add (mul_le_mul v.approx (pow_le_pow_left₀ (norm_nonneg _) v.start 2)
    (by positivity) (by norm_num))
    (mul_le_mul (mul_le_mul v.size ht (norm_nonneg _) (by norm_num)) v.start
      (norm_nonneg _) (by norm_num))).trans (by norm_num)

theorem actual (hp : Profile m F M) (hd : tiny d) (hx : x ∈ Icc start 96)
    (hk : k ∈ Ico 1 m) :
    Model (root m k) (Maple.vector m F (d*x)) (quotient m k F (d*x)) (d/m*x) := by
  have hs := hd.inner hx
  have he := hd.ratio hp.order.1
  have hx' := lt_of_lt_of_le (by norm_num [Lime.start] : (0:ℝ)<start) hx.1
  obtain ⟨hf,hg⟩ := relation hp hs hk
  rw [show d*x/m = d/m*x by ring] at hf
  exact ⟨Lens.root_norm _ _,base hp.order hk,bound hp hs,local_bound hp hs,
    ⟨mul_nonneg he.1.le hx'.le,(mul_le_mul he.2 hx.2 hx'.le (by norm_num)).trans (by norm_num)⟩,hf,hg⟩

end
end VortexM2.Acer
