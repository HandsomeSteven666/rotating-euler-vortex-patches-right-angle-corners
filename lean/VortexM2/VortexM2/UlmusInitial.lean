import VortexM2.UlmusThird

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

/-- No trigonometric lookup is needed for the zeroth moment. -/
theorem phase_eq (hm : 2 ≤ m) (hs : 0 < s) :
    Acer.phase (s/m)*inner m F s = conj (inner m F s) := by
  rw [inner,Ash.rebuild hm hs,Acer.phase,sq,mul_assoc,Maple.recover,
    starRingEnd_self_apply,mul_comm]
  rfl

theorem initial (hp : Profile m F M) (hs : range s) :
    inner m F s*powerSum m F s 0 = if m = 2 then conj (inner m F s) else -conj (inner m F s) := by
  have he := phase_eq (F:=F) hp.order.1 hs.1
  obtain ⟨_,_⟩ := hp.order
  interval_cases m
  · rw [two_start,if_pos rfl,mul_comm,← he,Nat.cast_ofNat]
  · rw [(three hp hs).1,if_neg (by decide : ¬(3:ℕ) = 2),mul_neg,mul_comm,← he,Nat.cast_ofNat]

theorem first (hp : Profile 3 F M) (hs : range s) :
    D₃ (inner 3 F s)*powerSum 3 F s 1 = -(2*inner 3 F s+1)*powerSum 3 F s 0 := by
  rw [(three hp hs).2.1,(three hp hs).1,neg_mul_neg]

theorem single_bound (hp : Profile m F M) (hs : range s) (hk : k ∈ Ico 1 m) (n : ℕ) :
    ‖amplitude m k F s n‖ ≤ 1 := by
  rw [amplitude,norm_mul,norm_pow,norm_pow,Ash.direction_norm,one_pow,one_mul]
  exact pow_le_one₀ (norm_nonneg _) (relation hp hs hk).2

theorem trace_bound (hp : Profile m F M) (hs : range s) (n : ℕ) :
    ‖powerSum m F s n‖ ≤ 2 := by
  have ho := hp.order
  rw [powerSum]
  have hf := single_bound hp hs (show 1 ∈ Ico 1 m from ⟨le_rfl,ho.1⟩) n
  split
  · exact hf.trans (by norm_num)
  next h =>
    have hg := single_bound hp hs (show 2 ∈ Ico 1 m from ⟨by decide,by have := ho.1;omega⟩) n
    exact (norm_add_le _ _).trans ((add_le_add hf hg).trans (by norm_num))

end
end VortexM2.Ulmus
