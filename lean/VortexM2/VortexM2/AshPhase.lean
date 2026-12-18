import VortexM2.AspenModels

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

def ratio (k : ℕ) (e : ℝ) := if k = 0 then e else (1:ℝ)

def anchor (k : ℕ) (e : ℝ) (B : ℂ) := 1+(ratio k e:ℂ)*B

def foot (m k : ℕ) (e x : ℝ) (V : ℂ) :=
  if k = 0 then x*V else conj (root m k)*(1+(e:ℂ)*x*V)-1

def major (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) :=
  foot m k (d/m) x (Maple.vector m F (d*x))

def shift (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (p : Bool) :=
  -Maple.pick p (Maple.vector m F d)

theorem scale_eq (k : ℕ) (e : ℝ) : scale k e*ratio k e = e := by
  unfold scale ratio
  split <;> simp

theorem direction_eq (m k : ℕ) (s : ℝ) :
    Clover.direction m k s = root m k*polarUnit (s/m) := by
  rw [Clover.direction,Lens.root_eq,← polarUnit_add,Orbit.angle,Orbit.angle,add_zero,add_div]

theorem gap_eq (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) (p : Bool) :
    Maple.gap m k F d x p = Clover.direction m k (d*x)*shift m F d p := by
  rw [Maple.gap_eq,shift,mul_comm]

theorem rebuild (hm : 2 ≤ m) (hs : 0 < s) (F : ℝ → ℝ) :
    1+((s/m:ℝ):ℂ)*Maple.vector m F s = conj (mfoldPolarPoint m s (F s)) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn : (↑(s/m:ℝ):ℂ) ≠ 0 := by exact_mod_cast (div_pos hs hp).ne'
  rw [Maple.vector,mul_div_cancel₀ _ hn,add_sub_cancel]

theorem radial (hm : 2 ≤ m) (hd : 0 < d) (hx : 0 < x) (F : ℝ → ℝ) (k : ℕ) :
    (rad m (F (d*x)):ℂ) =
      Clover.direction m k (d*x)*anchor k (d/m) (major m k F d x) := by
  have he := rebuild hm (mul_pos hd hx) F
  rw [show (↑(d*x/(m:ℝ)):ℂ) = (↑(d/m:ℝ):ℂ)*x by push_cast; ring] at he
  by_cases hk : k = 0
  · subst k
    rw [anchor,ratio,major,foot,if_pos rfl,if_pos rfl,← mul_assoc,he,
      Maple.zero_direction,Maple.recover]
  rw [anchor,ratio,major,foot,if_neg hk,if_neg hk,Complex.ofReal_one,one_mul,he,
    add_sub_cancel,direction_eq,show ∀ a b c d : ℂ, a*b*(c*d) = a*c*(b*d) by intros;ring,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Lens.root_norm,one_pow,Complex.ofReal_one,
    one_mul,Maple.recover]

theorem base_eq (hm : 2 ≤ m) (hd : 0 < d) (hx : 0 < x) (F : ℝ → ℝ) (k : ℕ) :
    Maple.base m k F d x = Clover.direction m k (d*x)*major m k F d x := by
  by_cases hk : k = 0
  · subst k
    rw [Maple.base_zero hx,major,foot,if_pos rfl]
    ring
  rw [Maple.base_other hm hk hd x F,radial hm hd hx F k,anchor,ratio,if_neg hk,
    Complex.ofReal_one,one_mul,mul_add,mul_one,add_sub_cancel_left]

end
end VortexM2.Ash
