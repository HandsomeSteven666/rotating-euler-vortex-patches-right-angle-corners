import VortexM2.UlmusPowers

open Filter Set
namespace VortexM2.Ulmus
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

open BoundaryLog (Small ratio series piece)
open Lens (root)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}
open Acer (quotient)
theorem three (hp : Profile 3 F M) (hs : range s) :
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
  obtain ⟨h₀,h₁,hu,ht⟩ := algebra hr hm hq hv
  dsimp only
  simp only [powerSum,if_neg (show ¬(3:ℕ) = 2 by decide),amplitude_eq,pow_zero,pow_one,mul_one,
    Nat.cast_ofNat]
  refine ⟨?_,?_,fun n => recurrence hu ht n⟩
  · linear_combination Acer.phase (s/3)*h₀
  linear_combination Acer.phase (s/3)*h₁

theorem recurrence_three (hp : Profile 3 F M) (hs : range s) (n : ℕ) :
    D₃ (inner 3 F s)*powerSum 3 F s (n+2) =
      -(inner 3 F s+2)*powerSum 3 F s (n+1)-powerSum 3 F s n :=
  (three hp hs).2.2 n

end
end VortexM2.Ulmus
