import VortexM2.IlexModels

open Filter Set
namespace VortexM2.Ilex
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

open Frond (Pair Represents)
open Petal (sub mul bounded sub_ok mul_ok)
open Bud (scalar scalar_ok)
variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

def piD := Stem.piCode/2^17
def logD : ℤ := (Calyx.l2:ℤ)/128
def piH := Stem.piCode/2^18
def root (p : Bool) : ℂ := if p then (Real.pi:ℂ)*I else (Real.log 2:ℂ)+(Real.pi:ℂ)/2*I
def anchor (p : Bool) : ℂ := if p then ⟨0,piD/2^103⟩ else ⟨logD/2^103,piH/2^103⟩
def fixed (p : Bool) := if p then number 0 piD else number logD piH

theorem fixed_ok (p : Bool) : Represents (fixed p) (2^103) (fun _ => anchor p) := by
  cases p <;> simp only [fixed,anchor,Bool.false_eq_true,if_false,if_true] <;>
    apply number_ok <;> simp <;> ring

theorem anchor_close (p : Bool) : Willow.Close (root p) (anchor p) 6 (1/2^100) := by
  have ha := abs_le.mp Stem.link_pi
  have hb := Calyx.log2.1
  have hc := Calyx.log2.2
  norm_num [Stem.piCode,Calyx.l2] at ha hb hc
  have hn : |Real.pi| ≤ 4 := by rw [abs_le];constructor <;> linarith only [ha.1,ha.2]
  have hg : |Real.log 2| ≤ 1 := by rw [abs_le];constructor <;> linarith only [hb,hc]
  refine Willow.close (α:=5) ?_ ?_ (by norm_num)
  · cases p
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_I,norm_div,Complex.norm_ofNat,Complex.norm_real,
        Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      linarith only [hn,hg]
    simp only [root,if_true,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hn.trans (by norm_num)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  refine (add_le_add (b:=1/2^101) (d:=1/2^101) ?_ ?_).trans (by norm_num)
  all_goals
    unfold root
    generalize Real.log 2 = L at hb hc ⊢
    cases p <;> norm_num [anchor,piD,logD,piH,Stem.piCode,Calyx.l2,Complex.div_ofNat_re,
      Complex.div_ofNat_im,abs_le] <;> constructor <;> linarith only [ha.1,ha.2,hb,hc]

end
end VortexM2.Ilex
