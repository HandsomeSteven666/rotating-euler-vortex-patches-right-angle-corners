import VortexM2.MapleVelocity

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

open Complex (I)

def scale (k : ℕ) (e : ℝ) := if k = 0 then (1:ℝ) else e

def base (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) :=
  (scale k (d/m):ℂ)*Clover.phase m k F d 1 x

def gap (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) (p : Bool) :=
  step (d/m) (vertex m F d p) (Clover.direction m k (d*x))

theorem shifted (e : ℝ) (u c : ℂ) (r : ℝ) :
    chord e u c r = chord e 1 c r + step e u c := by
  rw [chord,chord,step]
  ring

theorem turn (he : 0 < e) (u c : ℂ) : c-(e:ℂ)*step e u c = u*c := by
  have hn : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  rw [step,← mul_assoc,mul_div_cancel₀ _ hn]
  ring

def coeff (e σ r g : ℝ) (c B T D dD : ℂ) :=
  let A := B+(σ:ℂ)*T
  let v := c-(e:ℂ)*T
  let w := -(g:ℂ)*r-I*c
  (r:ℂ)+v-((2*(-(g:ℂ)*r-I*v)*B+A*w)*(σ:ℂ)*D+A*B*dD)

def rest (σ r g : ℝ) (c B T D dC : ℂ) :=
  let A := B+(σ:ℂ)*T
  (-T)*((r:ℂ)+c)-(A*D*(σ:ℂ)*T*(r:ℂ)*((g:ℂ)+I)+dC)

theorem coeff_eq (he : 0 < e) (σ r g : ℝ) (c u D dD : ℂ) :
    coeff e σ r g c (σ*chord e 1 c r) (step e u c) D dD =
      (r:ℂ)+u*c-Clover.first (chord e u c r) (chord e 1 c r)
        ((σ:ℂ)^2*D) (velocity r g u c) (velocity r g 1 c) ((σ:ℂ)^2*dD) := by
  simp only [coeff,turn he,Clover.first,velocity,one_mul,mul_one]
  rw [shifted e u]
  ring

theorem rest_eq (e σ r g : ℝ) (c u D dC : ℂ) :
    rest σ r g c (σ*chord e 1 c r) (step e u c) D dC =
      Clover.lower e u c r-Clover.second (chord e u c r) (chord e 1 c r)
        ((σ:ℂ)^2*D) (velocity r g u c) (velocity r g 1 c) dC := by
  rw [Clover.second,cross,shifted e u]
  simp only [rest,Clover.lower,step]
  ring

def rescale (σ : ℝ) (w : Witness) : Witness :=
  ⟨fun x => (σ:ℂ)^2*w.p x,w.q⟩

theorem value_eq (w : Witness) (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) (p : Bool) :
    (rescale (scale k (d/m)) w).value m k F d (vertex m F d p) x =
    let B := base m k F d x
    let T := gap m k F d x p
    (B+scale k (d/m)*T)*B*w.p x*
      Clover.response (Clover.phase m k F d (vertex m F d p) x) (Clover.phase m k F d 1 x)+
      w.q x := by
  simp only [Witness.value,Clover.form,rescale,base,gap,Clover.phase]
  rw [shifted _ (vertex m F d p)]
  ring

end
end VortexM2.Maple
