import VortexM2.SorbusRange

open Filter Set
namespace VortexM2.Sorbus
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

open Ulmus (mix powerSum)
open Acer (moment)
open Prunus (tableAt liftP rateP slope valueB Within)
variable {B₀ B₁ : ℕ → ℂ} {δ ε : ℝ}

def layer (m : ℕ) (F : ℝ → ℝ) (d : ℝ) := fun x => ray m F d x-main m F d x

theorem tip (hp : Profile m F M) (hd : Ulmus.window d) (hl : start ≤ cut d) (hr : cut d ≤ 96) :
    Track (layer m F d) start (cut d)
      (linear m F d (cut d)-linear m F d start) (58/10^15) := by
  have ht : Track (layer m F d) start (cut d)
      (linear m F d (cut d)-linear m F d start)
      ((24/10^19+650*(d/m)*(1/40000000))*(cut d-start)) := by
    apply Track.step _ hl
    intro x hx
    have hh : d*x ∈ Ioc (0:ℝ) (7/10^9) := by
      have hx' := lt_of_lt_of_le (by norm_num [Lime.start] : 0 < start) hx.1
      exact ⟨mul_pos hd.1 hx',(mul_le_mul_of_nonneg_left hx.2 hd.1.le).trans (product hd.1)⟩
    exact ⟨_,linear_deriv _ _ _ _,response_error hp hd ⟨hx.1,hx.2.trans hr⟩
      (Prunus.small_input hp hh) (by norm_num)⟩
  have ha : 2 ≤ (m:ℝ) := by exact_mod_cast hp.order.1
  have hm : 0 < (m:ℝ) := by linarith only [ha]
  have hd' : d/m*cut d ≤ (7/10^9)/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hm]
    linarith only [product hd.1,ha]
  apply ht.round
  rw [sub_self,abs_zero,add_zero]
  have hn := (hd.ratio hp.order.1).1
  have hu := mul_le_mul_of_nonneg_left (show cut d-start ≤ cut d by
    linarith only [show 0 < start by norm_num [Lime.start]])
    (by positivity : 0 ≤ 24/10^19+650*(d/m)*(1/40000000))
  linarith only [hd',hu,hr]

theorem bulk (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    let d := site y
    Track (layer m F d) (cut d) 96 (primitive m F d 96-primitive m F d (cut d))
      (1/10^15) := by
  have hd := window hy
  have hl := inside hy
  have ht : Track (layer m F (site y)) (cut (site y)) 96
      (primitive m F (site y) 96-primitive m F (site y) (cut (site y)))
      ((24/10^19+650*(site y/m)*(1/2^66))*(96-cut (site y))) := by
    apply Track.step _ hl.2
    intro x hx
    have hs : x ∈ Icc start 96 := ⟨hl.1.trans hx.1,hx.2⟩
    have hn := lt_of_lt_of_le (by norm_num [Lime.start] : 0 < start) hs.1
    have he := coordinate hd.1 hn
    have hw := Prunus.middle hp (reach hy hx) (he.symm ▸ hd.inner hs)
    rw [he] at hw
    exact ⟨_,deriv _ _ _ hn,response_error hp hd hs hw (by norm_num)⟩
  apply ht.round
  rw [sub_self,abs_zero,add_zero]
  have hn := Real.exp_pos (Sap.time (site y)-20)
  change 0 < cut (site y) at hn
  have hh := hd.ratio hp.order.1
  linarith only [hn,hh.2,mul_nonneg hh.1.le hn.le]

end
end VortexM2.Sorbus
