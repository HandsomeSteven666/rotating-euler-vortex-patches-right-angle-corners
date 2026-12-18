import VortexM2.CotinusPowers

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

theorem single_bound (hp : Profile m F M) (hs : s ∈ Ioc 0 Real.pi) (hk : k ∈ Ico 1 m) {n : ℕ} (hn : n ≤ 16) :
    ‖amplitude m k F s n‖ ≤ 40 := by
  rw [amplitude,norm_mul,norm_pow,norm_pow,Ash.direction_norm,one_pow,one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (relation hp hs hk).2 n).trans ?_
  exact (pow_le_pow_right₀ (show (1:ℝ) ≤ 5/4 by norm_num) hn).trans (by norm_num)

theorem trace_bound (hp : Profile m F M) (hs : s ∈ Ioc 0 Real.pi) {n : ℕ} (hn : n ≤ 16) :
    ‖powerSum m F s n‖ ≤ 80 := by
  have ho := hp.order
  rw [powerSum]
  have hf := single_bound hp hs (show 1 ∈ Ico 1 m from ⟨le_rfl,ho.1⟩) hn
  split
  · exact hf.trans (by norm_num)
  next h =>
    have hg := single_bound hp hs (show 2 ∈ Ico 1 m from ⟨by decide,by have := ho.1;omega⟩) hn
    exact (norm_add_le _ _).trans ((add_le_add hf hg).trans (by norm_num))

structure Laws (m : ℕ) (z : ℂ) (b : ℕ → ℂ) : Prop where
  first : z*b 0 = target m z
  two : m = 2 → ∀ n, (z+1)*b (n+1) = -b n
  three : m = 3 → ∀ n, expr z b n = 0
  bound : ∀ n ≤ 16, ‖b n‖ ≤ 80

theorem laws (hp : Profile m F M) (hs : s ∈ Ioc 0 Real.pi) :
    Laws m (inner m F s) (powerSum m F s) := by
  refine ⟨zeroth hp hs,?_,?_,fun _ => trace_bound hp hs⟩
  · rintro rfl n
    exact two_step hp hs n
  rintro rfl n
  cases n with
  | zero =>
    simp only [expr,factor,before,if_true,zero_add,add_zero,start_three hp hs,neg_mul,
      neg_add_cancel]
  | succ n =>
    simp only [expr,factor,before,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [recurrence_three hp hs n]
    ring

structure Residual (m : ℕ) (z : ℂ) (b : ℕ → ℂ) : Prop where
  first : ‖z*b 0-target m z‖ ≤ 1/2^74
  two : m = 2 → ∀ n < 16, ‖(z+1)*b (n+1)+b n‖ ≤ 1/2^74
  three : m = 3 → ∀ n < 16, ‖expr z b n‖ ≤ 1/2^74

end
end VortexM2.Cotinus
