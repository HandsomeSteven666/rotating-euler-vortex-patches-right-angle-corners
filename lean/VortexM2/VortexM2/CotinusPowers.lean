import VortexM2.CotinusCollapse
import VortexM2.PrunusStable

open Filter Set
namespace VortexM2.Cotinus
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

open Ulmus (inner powerSum amplitude D₃ amplitude_eq)
open Acer (quotient denom)
open Lens (root)
open Prunus (target factor expr before)
variable {B₀ B₁ : ℕ → ℂ} {δ : ℝ}

theorem relation (hp : Profile m F M) (hs : s ∈ Ioc 0 Real.pi) (hk : k ∈ Ico 1 m) :
    let v := Maple.vector m F s
    let Q := quotient m k F s
    denom (root m k) (s/m) v * Q = 1 ∧ ‖Q‖ ≤ 5/4 := by
  have hh := separated (Ash.direction_norm m k s) (quadrant hp.order hk hs)
    (show 0 ≤ rad m (F s) from (Real.exp_pos _).le)
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 4/5) hh)
  have h : (rad m (F s):ℂ)-Clover.direction m k s =
      Clover.direction m k s*denom (root m k) (s/m) (Maple.vector m F s) := by
    rw [denom,mul_sub,mul_one,Ash.rebuild hp.order.1 hs.1,Ash.direction_eq]
    congr 1
    rw [show ∀ a b c d : ℂ, a*b*(c*d)=a*c*(b*d) by intros;ring,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Lens.root_norm,one_pow,Complex.ofReal_one,one_mul,Maple.recover]
  dsimp only [quotient]
  constructor
  · rw [← mul_div_assoc,mul_comm,← h,div_self hn]
  rw [norm_div,Ash.direction_norm]
  rw [div_le_iff₀ (by linarith only [hh])]
  linarith only [hh]

theorem two_step (hp : Profile 2 F M) (hs : s ∈ Ioc 0 Real.pi) (n : ℕ) :
    (inner 2 F s+1)*powerSum 2 F s (n+1) = -powerSum 2 F s n := by
  have hh := (relation hp hs (show 1 ∈ Ico 1 2 by decide)).1
  change (conj (root 2 1)*inner 2 F s-1)*quotient 2 1 F s = 1 at hh
  rw [Acer.two,map_neg,map_one] at hh
  simp only [powerSum,if_true,amplitude,pow_succ (quotient 2 1 F s)]
  linear_combination -(Clover.direction 2 1 s^2*quotient 2 1 F s^n)*hh

theorem three (hp : Profile 3 F M) (hs : s ∈ Ioc 0 Real.pi) :
    let a := inner 3 F s
    let B := powerSum 3 F s
    B 0 = -Acer.phase (s/3) ∧ D₃ a*B 1 = (2*a+1)*Acer.phase (s/3) ∧
    ∀ n, D₃ a*B (n+2) = -(a+2)*B (n+1)-B n := by
  have hr : root 3 1+root 3 2 = -1 := by rw [Acer.three_pair.1,Acer.three_pair.2];ring
  have hm : root 3 1*root 3 2 = 1 := by
    rw [Acer.three_pair.1,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Lens.root_norm,one_pow,Complex.ofReal_one]
  have hq := (relation hp hs (show 1 ∈ Ico 1 3 by decide)).1
  have hv := (relation hp hs (show 2 ∈ Ico 1 3 by decide)).1
  change (conj (root 3 1)*inner 3 F s-1)*quotient 3 1 F s = 1 at hq
  change (conj (root 3 2)*inner 3 F s-1)*quotient 3 2 F s = 1 at hv
  rw [← Acer.three_pair.1] at hq
  rw [Acer.three_pair.1,starRingEnd_self_apply] at hv
  obtain ⟨h₀,h₁,hu,ht⟩ := Ulmus.algebra hr hm hq hv
  dsimp only
  simp only [powerSum,if_neg (show ¬(3:ℕ) = 2 by decide),amplitude_eq,pow_zero,pow_one,mul_one,
    Nat.cast_ofNat]
  refine ⟨?_,?_,fun n => Ulmus.recurrence hu ht n⟩
  · linear_combination Acer.phase (s/3)*h₀
  linear_combination Acer.phase (s/3)*h₁

theorem recurrence_three (hp : Profile 3 F M) (hs : s ∈ Ioc 0 Real.pi) (n : ℕ) :
    D₃ (inner 3 F s)*powerSum 3 F s (n+2) =
      -(inner 3 F s+2)*powerSum 3 F s (n+1)-powerSum 3 F s n :=
  (three hp hs).2.2 n

theorem zeroth (hp : Profile m F M) (hs : s ∈ Ioc 0 Real.pi) :
    inner m F s*powerSum m F s 0 = if m = 2 then conj (inner m F s) else -conj (inner m F s) := by
  have he := Ulmus.phase_eq (F:=F) hp.order.1 hs.1
  obtain ⟨_,_⟩ := hp.order
  interval_cases m
  · rw [Ulmus.two_start,if_pos rfl,mul_comm,← he,Nat.cast_ofNat]
  · rw [(three hp hs).1,if_neg (by decide : ¬(3:ℕ) = 2),mul_neg,mul_comm,← he,Nat.cast_ofNat]

theorem start_three (hp : Profile 3 F M) (hs : s ∈ Ioc 0 Real.pi) :
    D₃ (inner 3 F s)*powerSum 3 F s 1 = -(2*inner 3 F s+1)*powerSum 3 F s 0 := by
  rw [(three hp hs).2.1,(three hp hs).1,neg_mul_neg]

end
end VortexM2.Cotinus
