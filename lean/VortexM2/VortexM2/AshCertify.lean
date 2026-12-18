import VortexM2.AshDeriv

open Filter Set
namespace VortexM2.Ash
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord lead vertex Witness Packet)
open Complex (I)
open Maple (scale)
open Lens (root)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def Check (w : Witness) (m k : ℕ) (P F : ℝ → ℝ) (d x : ℝ) (p : Bool) (ε δ : ℝ) : Prop :=
  let e := d/m
  let g := Maple.slope P (d*x)
  let B := major m k F d x
  let T := shift m F d p
  ∃ dD dC, HasDerivAt w.p dD x ∧ HasDerivAt w.q dC x ∧
    ‖leading k e g B T (w.p x) dD‖ ≤ ε ∧ ‖trailing k e g B T (w.p x) (w.q x) dC‖ ≤ δ

variable {w : Witness} {p₀ : Bool} {ε δ : ℝ} {pack : Packet}

theorem sound (hm : 2 ≤ m) (hd : 0 < d) (hx : 0 < x) (hc : Check w m k P F d x p₀ ε δ) :
    Maple.Check (rotate m k d w) m k P F d x p₀ ε δ := by
  obtain ⟨dD,dC,hD,hC,hf,hg⟩ := hc
  refine ⟨_,_,first hD m k d,second hC m k d,?_,?_⟩
  · exact (coefficient hm hd hx F k p₀ _ _ _).trans_le hf
  · exact (constant hm hd hx F k p₀ _ _ _ _).trans_le hg

def packAt (m : ℕ) (d : ℝ) (pack : Packet) : Packet :=
  fun k p => rotate m k d (pack k p)

def value (m : ℕ) (F : ℝ → ℝ) (pack : Packet) (d x : ℝ) :=
  Maple.value m F (packAt m d pack) d x

theorem certify (hg : Maple.Graph m P F M) (hd : d ∈ Ioc 0 Real.pi)
    (ha : Clover.floor ≤ a) (hab : a ≤ b) (hb : b ≤ Clover.ceiling d)
    (hc : ∀ x ∈ Icc a b, ∀ k < m, ∀ p, Check (pack k p) m k P F d x p ε δ) :
    Clover.Track (Clover.ray m F d) a b (value m F pack d b-value m F pack d a)
      (m*(2*(ε*2^15+δ))*(b-a)) :=
  Maple.certify (pack:=packAt m d pack) hg hd ha hab hb
    (fun x hx k hk p => sound hg.order hd.1 (Clover.floor_pos.trans_le (ha.trans hx.1))
      (hc x hx k hk p))

def response (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) (p : Bool) :=
  Clover.response (Clover.phase m k F d (vertex m F d p) x) (Clover.phase m k F d 1 x)/
    Clover.direction m k (d*x)

def endValue (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) (p : Bool) (D C : ℂ) :=
  let B := major m k F d x
  let A := B+(scale k (d/m):ℂ)*shift m F d p
  Clover.direction m k (d*x)^2*(A*B*D*response m k F d x p+C)

theorem end_eq (hm : 2 ≤ m) (hd : 0 < d) (hx : 0 < x)
    (F : ℝ → ℝ) (k : ℕ) (p : Bool) (w : Witness) :
    (Maple.rescale (scale k (d/m)) (rotate m k d w)).value m k F d (vertex m F d p) x =
      endValue m k F d x p (w.p x) (w.q x) := by
  rw [Maple.value_eq]
  simp only [endValue,rotate,base_eq hm hd hx,gap_eq,response]
  ring

end
end VortexM2.Ash
