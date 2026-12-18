import VortexM2.AlderModels

open Filter Set
namespace VortexM2.Willow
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

open Stem (first rate code poly evaluated slope)

def digits : ℕ := 0x80f782663508644e345beb344f8e4a78045c2474f2bc06ff45364311a7809f97d911834d043de9ad385fbdc9dda30c77246b35e4fbbcb9fa83db57fa9207619b4ef46b25344aa211456093bc99eaa067d32d38d8ccce54a332d0d5b526cbcc958343aabd65a111e3182bb50d3517915cacda7c5719aa501b39535a9061976a59d4c58dc7757a9297fa73371baf9fea9f0c02c22bc46d275daa39d5b6acfb3edc6b98a2874c4126f8ee728a53d79a7db124b5e19e2bd1cf5dde9f4ccad06cdb44f579a9e8f06edb36688eb8f5403ac7b0d17c5c38e1af3c0de0368c27f455fe820edac6b31db7a

def test (w : ℕ) :=
  decide ((first w-2^120).natAbs ≤ 8) &&
  Block.test field 129 4096 (Block.plus field (rate w 3) ((code w).scale (-16)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
set_option exponentiation.threshold 2048 in
theorem checked : test digits = true := by decide +kernel

theorem motion {w : ℕ} (hc : test w = true) (ht : t ∈ Icc (1:ℝ) 2) :
    |slope w 3 t-evaluated w 3 t| ≤ 1/2^105 := by
  have hn : t ∈ Icc (knot 3) (knot (3+1)) := by norm_num [knot]; exact ht
  rw [test,Bool.and_eq_true] at hc
  have he := (Stem.rate_ok w (by decide : 3 < 10)).plus ((Stem.code_ok w).scale (-16))
  have hh := he.bound hc.2 (Frond.position_mem hn)
  rw [Frond.time_eq] at hh
  push_cast at hh
  rw [evaluated,abs_le]
  rw [abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem compare {D : ℝ → ℝ} (hf : ∀ u, HasDerivAt F (D u) u)
    (ht : t ∈ Icc (1:ℝ) 2) (ha : |F 1-1| ≤ 1/2^105)
    (he : ∀ u ∈ Icc (1:ℝ) 2, |D u-F u| ≤ 1/2^105) :
    |F t-Real.exp (t-1)| ≤ 1/2^102 := by
  have hd (u : ℝ) (_ : u ∈ Icc (1:ℝ) 2) :
      HasDerivWithinAt (fun z => Real.exp (1-z)*F z)
        (Real.exp (1-u)*(D u-F u)) (Icc (1:ℝ) 2) u := by
    apply HasDerivAt.hasDerivWithinAt
    convert (((hasDerivAt_id' u).const_sub 1).exp.mul (hf u)) using 1
    ring
  have hb (u : ℝ) (hu : u ∈ Icc (1:ℝ) 2) :
      ‖Real.exp (1-u)*(D u-F u)‖ ≤ 1/2^105 := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hu.1)) (he u hu)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hh := (convex_Icc (1:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (left_mem_Icc.mpr (by norm_num)) ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1),
      sub_self,Real.exp_zero,one_mul] at hh
  have hm : |Real.exp (1-t)*F t-1| ≤ 1/2^104 :=
    (abs_sub_le _ (F 1) _).trans (by linarith only [hh,ha,ht.2])
  have hu : Real.exp (t-1) ≤ 3 := (Real.exp_le_exp.mpr
    (by linarith only [ht.2] : t-1 ≤ 1)).trans (by linarith only [Real.exp_one_lt_d9])
  rw [show F t-Real.exp (t-1) = Real.exp (t-1)*(Real.exp (1-t)*F t-1) by
    rw [mul_sub,← mul_assoc,← Real.exp_add,show t-1+(1-t) = 0 by ring,Real.exp_zero,
      one_mul,mul_one],abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul hu hm (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem initial {w : ℕ} (hc : test w = true) : |evaluated w 3 1-1| ≤ 1/2^105 := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h := Stem.distance hc.1
  push_cast at h
  rw [show (1:ℝ) = knot 3 by norm_num [knot],Stem.left,show knot 3 = 1 by norm_num [knot]]
  norm_num at h ⊢
  exact h.trans (by norm_num)

theorem growth {w : ℕ} (hc : test w = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |poly w x-Real.exp (Alder.inner x)| ≤ 1/2^102 := by
  have ht : 1+Alder.inner x ∈ Icc (1:ℝ) 2 := by
    unfold Alder.inner
    constructor <;> linarith only [hx.1,hx.2]
  have hh := compare (Stem.derive w 3) ht (initial hc) (fun _ => motion hc)
  rw [evaluated,show position 3 (1+Alder.inner x) = x by
    norm_num [position,Sap.span,knot,Alder.inner];ring,add_sub_cancel_left] at hh
  exact hh

end
end VortexM2.Willow
