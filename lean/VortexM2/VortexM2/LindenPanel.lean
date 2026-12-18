import VortexM2.LindenCrop

open Filter Set
namespace VortexM2.Linden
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

open Cassis (Input Pair Panel panel)
open Density (mass)
open Alder (value)
open Cedar (Grid)
variable {w l : ℕ} {p : Input} {q : Pair} {a₀ b₀ : ℤ}

open Laurel (State band)
open Cassis (time ideal Near)

structure Width where
  r : ℕ
  i : ℕ

structure Plan where
  e : ℕ
  v : Width
  u : Width
  g : Width

def scalar (p : Input) (l : ℕ) (x y : ℝ) := value 0 (rows p l) x y/2^110
def pair (q : Pair) (a : Width) (x y : ℝ) : ℂ := ⟨scalar q.r a.r x y,scalar q.i a.i x y⟩
def state (p : Panel) (c : Plan) (x y : ℝ) : State :=
  ⟨scalar p.e c.e x y,pair p.v c.v x y,pair p.u c.u x y,pair p.g c.g x y,0,0,0⟩

def ok (q : Pair) (a : Width) := test q.r a.r && test q.i a.i
def check (m j : ℕ) (c : Plan) :=
  let p := panel m j
  test p.e c.e && ok p.v c.v && ok p.u c.u && ok p.g c.g

theorem omitted (hc : test p l = true) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |p.atPoint x y-scalar p l x y| ≤ 1/2^80 := by
  rw [test,decide_eq_true_eq] at hc
  have he : (loss l p.data:ℝ) ≤ 2^30 := by exact_mod_cast hc
  have hh : |value 0 p.data x y-value 0 (rows p l) x y| ≤ 2^30 :=
    (crop (p.degree+1) l p.rows 0 hx hy).trans he
  rw [Cassis.Input.atPoint,scalar,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2^110)]
  linarith only [hh]

theorem real_bound (ht : Cassis.verify j p w = true) (hc : test p l = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Cassis.atTime w (time (band j) x y)-scalar p l x y| ≤ 1/2^79 :=
  (abs_sub_le _ _ _).trans ((add_le_add (Cassis.input_ok ht hx hy)
    (omitted hc hx hy)).trans (by norm_num))

theorem pair_bound {a : Width} {v : Cassis.Vector}
    (ht : q.test j v = true) (hc : ok q a = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖v.val (time (band j) x y)-pair q a x y‖ ≤ 1/2^78 := by
  rw [Cassis.Pair.test,Bool.and_eq_true] at ht
  rw [ok,Bool.and_eq_true] at hc
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  exact (add_le_add (real_bound ht.1 hc.1 hx hy) (real_bound ht.2 hc.2 hx hy)).trans (by norm_num)

theorem good {c : Plan} (hm : m ∈ Icc 2 3) (hj : j < 8) (hc : check m j c = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    Near (ideal m (time (band j) x y)) (state (panel m j) c x y) := by
  have ht := Cassis.pass_grid hm hj
  simp only [Cassis.allInputs,check,Bool.and_eq_true] at hc ht
  refine ⟨?_,pair_bound ht.1.1.2 hc.1.1.2 hx hy,pair_bound ht.1.2 hc.1.2 hx hy,
    pair_bound ht.2 hc.2 hx hy⟩
  simp only [ideal,state,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (real_bound ht.1.1.1 hc.1.1.1 hx hy).trans (by norm_num)

end
end VortexM2.Linden
