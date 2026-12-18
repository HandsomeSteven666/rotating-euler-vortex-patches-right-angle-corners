import VortexM2.CloverUniform
import VortexM2.CloverSlit

open Filter Set
namespace VortexM2.Clover
noncomputable section
open Sector
open BoundaryLog
open Primitive (rad)
open Graded (place table)
open Complex (log)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def vertex (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (p : Bool) :=
  let u := mfoldPolarPoint m d (F d)
  if p then conj u else u

def direction (m k : ℕ) (s : ℝ) := polarUnit (Orbit.angle m k s)
def phase (m k : ℕ) (F : ℝ → ℝ) (d : ℝ) (u : ℂ) (x : ℝ) :=
  chord (d/m) u (direction m k (d*x)) (rad m (F (d*x)))

def lead (m k : ℕ) (F : ℝ → ℝ) (d : ℝ) (u : ℂ) (x : ℝ) :=
  (rad m (F (d*x)):ℂ)+u*direction m k (d*x)

def constant (m k : ℕ) (F : ℝ → ℝ) (d : ℝ) (u : ℂ) (x : ℝ) :=
  lower (d/m) u (direction m k (d*x)) (rad m (F (d*x)))

def branch (m k : ℕ) (F : ℝ → ℝ) (d : ℝ) (u : ℂ) (x : ℝ) :=
  core (d/m) u (direction m k (d*x)) (rad m (F (d*x)))

theorem vertex_close (hg : Bridge.Frame P F M) (hd : d ∈ Ioc 0 Real.pi) (m : ℕ) (p : Bool) :
    ‖1-vertex m F d p‖ ≤ 6*(d/m) := by
  have ht := step_le m hd.1.le (hg.cap d hd).1 (hg.cap d hd).2.2
  rw [mul_div_assoc] at ht
  unfold vertex
  cases p
  · exact ht
  · change ‖1-conj _‖ ≤ _
    rwa [← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj]

theorem admissible (hm : 2 ≤ m) (hg : Bridge.Frame P F M) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc floor (ceiling d)) (k : ℕ) (p : Bool) :
    let z := phase m k F d (vertex m F d p) x
    let w := phase m k F d 1 x
    Allowed z ∧ w ∈ Complex.slitPlane ∧ ‖response z w‖ ≤ 2^15 := by
  have hs := within hd hx
  have hn : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he := div_pos hd.1 hn
  refine ⟨?_,base_safe hm hs (Real.exp_pos _).le he k,
    uniform hm hg hd hx k (vertex_close hg hd m p)⟩
  cases p
  · have hv := allowed_center hm hd hs he F k (x:=d*x+d) (Or.inl rfl)
    rw [shifted] at hv
    exact hv
  · have hv := allowed_center hm hd hs he F k (x:=d*x-d) (Or.inr rfl)
    rw [reversed] at hv
    exact hv

structure Witness where
  p : ℝ → ℂ
  q : ℝ → ℂ

def Witness.value (w : Witness) (m k : ℕ) (F : ℝ → ℝ) (d : ℝ) (u : ℂ) (x : ℝ) :=
  form (phase m k F d u x) (phase m k F d 1 x) (w.p x) (w.q x)

def Witness.Check (w : Witness) (m k : ℕ) (F : ℝ → ℝ) (d : ℝ) (u : ℂ) (x ε δ : ℝ) : Prop :=
  let z := phase m k F d u
  let b := phase m k F d 1
  ∃ dz db dp dq, HasDerivAt z dz x ∧ HasDerivAt b db x ∧
    HasDerivAt w.p dp x ∧ HasDerivAt w.q dq x ∧
    ‖lead m k F d u x-first (z x) (b x) (w.p x) dz db dp‖ ≤ ε ∧
    ‖constant m k F d u x-second (z x) (b x) (w.p x) dz db dq‖ ≤ δ

end
end VortexM2.Clover
