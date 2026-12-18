import VortexM2.JuniperAxes

open Filter Set
namespace VortexM2.Juniper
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

theorem left_model (hm : m ∈ Icc 2 3) (ht : t ∈ Icc (knot 9) (knot (9+1))) :
    |slope m t-Birch.approx m 9 t| ≤ 1/2^77 ∧
    ‖Petal.vector m 9 t-vector m t‖ ≤ 1/2^76 := by
  have hc := (verified hm).1
  simp only [left,Bool.and_eq_true] at hc
  have hx := Frond.position_mem ht
  have hg := sound hc.1.2 hx
  have hh := sound hc.1.1 hx
  rw [← left_arg,Int.cast_one,one_mul] at hg
  rw [← left_arg,Int.cast_neg,Int.cast_one,neg_one_mul,sub_neg_eq_add] at hh
  have hi := ((Petal.code_ok (Petal.im m 9)).plus (Bud.scalar_ok field (2^121))).bound hc.2 hx
  push_cast at hi
  have hu : |Petal.evaluated (Petal.im m 9) 9 t+1| ≤ 1/2^81 := by
    rw [Petal.evaluated,abs_le]
    rw [abs_le] at hi
    constructor <;> linarith only [hi.1,hi.2]
  refine ⟨hg,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  simp only [Petal.vector,vector,Aspen.linear,Complex.sub_re,Complex.neg_re,
    Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero,sub_neg_eq_add,
    Complex.sub_im,Complex.neg_im,Complex.add_im,Complex.ofReal_im,Complex.I_im,zero_add]
  rw [add_comm _ (high m t)]
  exact (add_le_add hh hu).trans (by norm_num)

theorem early (hp : Profile m F M) (ht : t ∈ Icc (64:ℝ) 128) :
    |slope m t-Maple.slope (Sepal.source m) (Grove.angle t)| ≤ 1/2^75 ∧
    ‖Maple.vector m F (Grove.angle t)-vector m t‖ ≤ 1/2^75 := by
  have hn : t ∈ Icc (knot 9) (knot (9+1)) := by norm_num [knot];exact ht
  have h := left_model hp.order hn
  refine ⟨(abs_sub_le _ _ _).trans ((add_le_add h.1
    (Birch.uniform hp.order (by decide : 9 < 10) hn)).trans (by norm_num)),?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (Maple.accurate hp.near (by decide : 9 < 10) hn) h.2).trans (by norm_num))

end
end VortexM2.Juniper
