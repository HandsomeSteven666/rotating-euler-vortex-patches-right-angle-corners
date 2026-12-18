import VortexM2.MapleReuse

open Filter Set
namespace VortexM2.Maple
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord lead vertex Witness Packet)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

structure Graph (m : ℕ) (P F : ℝ → ℝ) (M : ℝ) : Prop where
  order : 2 ≤ m
  frame : Bridge.Frame P F M
  diff : ∀ s ∈ Ioc 0 Real.pi, HasDerivAt F (slope P s) s

theorem graph2 : Graph 2 Bridge.P2 initialNewtonProfile (5*Real.pi) :=
  ⟨le_rfl,Bridge.frame2,fun _ hs => slope2 hs⟩

theorem graph3 : Graph 3 Bridge.P3 Solo.F (2*Real.pi) :=
  ⟨by decide,Bridge.frame3,fun _ hs => slope3 hs⟩

def Check (w : Witness) (m k : ℕ) (P F : ℝ → ℝ) (d x : ℝ) (p : Bool) (ε δ : ℝ) : Prop :=
  let e := d/m
  let σ := scale k e
  let r := rad m (F (d*x))
  let g := slope P (d*x)
  let c := Clover.direction m k (d*x)
  let B := base m k F d x
  let T := gap m k F d x p
  ∃ dD dC, HasDerivAt w.p dD x ∧ HasDerivAt w.q dC x ∧
    ‖coeff e σ r g c B T (w.p x) dD‖ ≤ ε ∧ ‖rest σ r g c B T (w.p x) dC‖ ≤ δ

variable {ε δ : ℝ} {w : Witness} {p₀ : Bool} {pack : Packet}

theorem sound (hg : Graph m P F M) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc Clover.floor (Clover.ceiling d))
    (hc : Check w m k P F d x p₀ ε δ) :
    (rescale (scale k (d/m)) w).Check m k F d (vertex m F d p₀) x ε δ := by
  have hm := hg.order
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hdv := phase_deriv hm hd.1 (hg.diff _ (Clover.within hd hx)) k
  obtain ⟨dD,dC,hD,hC,hh,ht⟩ := hc
  refine ⟨_,_,_,_,hdv (vertex m F d p₀),hdv 1,
    hD.const_mul ((scale k (d/m):ℂ)^2),hC,?_,?_⟩
  · rw [base,Clover.phase,gap,coeff_eq (div_pos hd.1 hp)] at hh
    exact hh
  · rw [base,Clover.phase,gap,rest_eq] at ht
    exact ht

def scaled (m : ℕ) (d : ℝ) (pack : Packet) : Packet :=
  fun k p => rescale (scale k (d/m)) (pack k p)

def value (m : ℕ) (F : ℝ → ℝ) (pack : Packet) (d x : ℝ) :=
  Clover.primitive (scaled m d pack) m F d x

theorem certify (hg : Graph m P F M) (hd : d ∈ Ioc 0 Real.pi)
    (ha : Clover.floor ≤ a) (hab : a ≤ b) (hb : b ≤ Clover.ceiling d)
    (hc : ∀ x ∈ Icc a b, ∀ k < m, ∀ p, Check (pack k p) m k P F d x p ε δ) :
    Clover.Track (Clover.ray m F d) a b (value m F pack d b-value m F pack d a)
      (m*(2*(ε*2^15+δ))*(b-a)) :=
  Clover.certify (pack:=scaled m d pack) hg.order hg.frame hd ha hab hb
    (fun x hx k hk p => sound hg hd (Icc_subset_Icc ha hb hx) (hc x hx k hk p))

end
end VortexM2.Maple
