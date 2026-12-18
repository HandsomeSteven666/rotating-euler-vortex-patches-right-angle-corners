import VortexM2.FlaxSteps
import VortexM2.FlaxChecks

open Filter Set
namespace VortexM2.Flax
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

def band : ℕ → Range
  | 0 => band0
  | 1 => band1
  | 2 => band2
  | _ => band3

def height (m : ℕ) : ℕ → Input
  | 0 => if m = 2 then h20 else h30
  | 1 => if m = 2 then h21 else h31
  | 2 => if m = 2 then h22 else h32
  | _ => if m = 2 then h23 else h33

def gradient (m : ℕ) : ℕ → Input
  | 0 => if m = 2 then g20 else g30
  | 1 => if m = 2 then g21 else g31
  | 2 => if m = 2 then g22 else g32
  | _ => if m = 2 then g23 else g33

theorem checked (hm : m ∈ Icc 2 3) (hi : i < 4) :
    test (band i) (height m i) (Juniper.height m) = true ∧
    test (band i) (gradient m i) (Juniper.gradient m) = true := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm;omega
  rcases he with rfl|rfl <;> interval_cases i
  · exact ⟨h_ok20,g_ok20⟩
  · exact ⟨h_ok21,g_ok21⟩
  · exact ⟨h_ok22,g_ok22⟩
  · exact ⟨h_ok23,g_ok23⟩
  · exact ⟨h_ok30,g_ok30⟩
  · exact ⟨h_ok31,g_ok31⟩
  · exact ⟨h_ok32,g_ok32⟩
  · exact ⟨h_ok33,g_ok33⟩

theorem verified (hi : i < 4) :
    Box (band i) ∧ Good (band i) (1/2^76) ∧
    Graded.unpack 49 (band i).digits = lift (band i).digits := by
  interval_cases i
  · exact ⟨box0,fun _ hx => (exp0 _ hx).trans (by norm_num),short0⟩
  · exact ⟨box1,fun _ hx => (exp1 _ hx).trans (by norm_num),short1⟩
  · exact ⟨box2,fun _ hx => (exp2 _ hx).trans (by norm_num),short2⟩
  · exact ⟨box3,fun _ hx => (exp3 _ hx).trans (by norm_num),short3⟩

def vector (m i : ℕ) (x y : ℝ) := Aspen.linear ((height m i).atPoint x y)
def factor (m i : ℕ) (x y : ℝ) : ℂ := ((gradient m i).atPoint x y:ℂ)+I

theorem arg_eq (q : Range) (x y : ℝ) : arg q x y = Juniper.loc (time q x y) := by
  rw [arg,Juniper.loc,time,Alder.outer,tau]
  ring

theorem error (hp : Profile m F M) (hi : i < 4) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    let s := site (band i) x y
    |(gradient m i).atPoint x y-Maple.slope (Sepal.source m) s| ≤ 1/2^74 ∧
    ‖Maple.vector m F s-vector m i x y‖ ≤ 1/2^74 := by
  have hb := (verified hi).1
  have hg := sound hb (checked hp.order hi).2 hx hy
  have hh := sound hb (checked hp.order hi).1 hx hy
  rw [arg_eq] at hg hh
  have h := Juniper.fit hp _ (hb.time hx hy)
  rw [site_eq]
  refine ⟨(abs_sub_le _ _ _).trans ((add_le_add hg h.1).trans (by norm_num)),?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h.2 le_rfl).trans ?_)
  rw [vector,Juniper.vector,Aspen.linear,Aspen.linear,neg_sub_neg,add_sub_add_right_eq_sub,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  unfold Juniper.high
  linarith only [hh]

end
end VortexM2.Flax
