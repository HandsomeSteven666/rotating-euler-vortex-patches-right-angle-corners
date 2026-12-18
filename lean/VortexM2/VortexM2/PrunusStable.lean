import VortexM2.PrunusSteps

open Filter Set
namespace VortexM2.Prunus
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

open Ulmus (D₃ inner powerSum)
variable {B₀ B₁ : ℕ → ℂ} {δ : ℝ}

def Within (b c : ℕ → ℂ) (δ : ℝ) :=
  ∀ n ≤ 5, ‖b n-c n‖ ≤ 8*4^n*δ

theorem stable (hm : m ∈ Icc 2 3) (hi : Input U V δ)
    (he : Laws m U B₀) (hv : Residual m V B₁) : Within B₀ B₁ δ := by
  have hd := hi.nonneg
  suffices hh : ∀ n ≤ 5, ‖B₀ n-B₁ n‖ ≤ 8*4^n*δ ∧
      ‖before B₀ n-before B₁ n‖ ≤ 8*4^n*δ from fun n hn => (hh n hn).1
  intro n hn
  induction n with
  | zero =>
    simp only [before,if_true,sub_self,norm_zero,pow_zero,mul_one]
    exact ⟨zero_error hi he hv,by positivity⟩
  | succ n ih =>
    obtain ⟨a₀,b₀⟩ := ih (by omega)
    have hw := mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num) (n:=n)) hd
    rw [pow_succ]
    constructor
    · obtain ⟨_,_⟩ := hm
      rcases (by omega : m = 2 ∨ m = 3) with ht|ht
      · linarith only [two_error hi he hv ht (show n < 5 by omega),a₀,hw,hd]
      linarith only [three_error hi he hv ht (show n < 5 by omega),a₀,b₀,hw,hd]
    simp only [before,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    linarith only [a₀,hw,hd]

theorem middle (hp : Profile m F M) (ht : t ∈ Icc (4:ℝ) 20)
    (hs : Ulmus.range (Grove.angle t)) :
    Within (powerSum m F (Grove.angle t)) (valueB m false (Salix.loc t)) (1/2^66) := by
  have hu := (Salix.control hp ht).u
  change Willow.Close (↑(Grove.angle t/m:ℝ)*Maple.vector m F (Grove.angle t))
    ((Salix.data m).u.eval (Salix.loc t)) (1/12) (1/2^80) at hu
  refine stable hp.order ?_ (laws hp hs) (residual hp.order false (Salix.inside ht))
  refine ⟨?_,?_,?_,le_rfl⟩
  · simp only [Ulmus.inner,valueA,Bool.false_eq_true,if_false,add_sub_add_left_eq_sub]
    exact hu.gap.trans (by norm_num)
  · rw [Ulmus.inner]
    exact (norm_add_le _ _).trans (by rw [norm_one];linarith only [hu.exact])
  simp only [valueA,Bool.false_eq_true,if_false,add_sub_cancel_left]
  exact hu.approx.trans (by norm_num)

theorem small_input (hp : Profile m F M) (hs : s ∈ Ioc (0:ℝ) (7/10^9)) :
    Within (powerSum m F s) (fun n => liftP (tableAt m n) 1) (1/40000000) := by
  have hu : Ulmus.range s := ⟨hs.1,hs.2.trans (by norm_num)⟩
  have hr := residual hp.order true (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  have he : ‖Ulmus.inner m F s-1‖ ≤ 1/40000000 := by
    have ha : 2 ≤ (m:ℝ) := by exact_mod_cast hp.order.1
    have hl : 0 < (m:ℝ) := by linarith only [ha]
    have h : s/m ≤ (7/10^9)/2 := (div_le_iff₀ hl).mpr (by linarith only [ha,hs.2])
    rw [Ulmus.inner,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (div_pos hs.1 hl)]
    exact (mul_le_mul h (Maple.vector_size hp.order.1 hp.graph.frame hu.phase)
      (norm_nonneg _) (by norm_num)).trans (by norm_num)
  apply stable hp.order _ (laws hp hu) hr
  change Input (Ulmus.inner m F s) 1 (1/40000000)
  exact ⟨he,(Willow.norm_le_norm_sub_add _ _).trans ((add_le_add he (norm_one (α:=ℂ)).le).trans
    (by norm_num)),by norm_num,by norm_num⟩

end
end VortexM2.Prunus
