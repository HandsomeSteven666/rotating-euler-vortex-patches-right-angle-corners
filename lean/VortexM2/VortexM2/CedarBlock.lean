import VortexM2.CedarProduct

open Set hiding prod
namespace VortexM2.Cedar
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y : ℝ} {Z W X Y : ℂ}

structure Block where
  dx : ℕ
  dy : ℕ
  word : ℤ
  cost : ℤ

abbrev Surface := ℝ → ℝ → ℝ

/-- The width is checked once, on the final product. Degrees grow monotonically. -/
def Exact (k w : ℕ) (b : Block) (f : Surface) : Prop :=
  2*b.dx < w → ∃ p : Poly,
    pack k p = b.word ∧ mass p ≤ b.cost ∧ Fits w (2*b.dx) 0 p ∧
    ∀ x y Z W, Circle x Z → Circle y W →
      eval w Z W 0 p = Z^b.dx*W^b.dy*(f x y:ℂ)

def scalar (l : ℤ) : Block := ⟨0,0,l,l.natAbs⟩

def Block.scale (b : Block) (l : ℤ) : Block :=
  ⟨b.dx,b.dy,l*b.word,(l.natAbs:ℤ)*b.cost⟩

def Block.times (p q : Block) : Block :=
  ⟨p.dx+q.dx,p.dy+q.dy,p.word*q.word,p.cost*q.cost⟩

def Block.promote (k w a b : ℕ) (p : Block) : Block :=
  ⟨a,b,bump k ((a-p.dx)+w*(b-p.dy))*p.word,p.cost⟩

def Block.plus (k w : ℕ) (p q : Block) : Block :=
  let a := max p.dx q.dx
  let b := max p.dy q.dy
  ⟨a,b,(p.promote k w a b).word+(q.promote k w a b).word,p.cost+q.cost⟩

def test (k w n q : ℕ) (b : Block) :=
  decide (2*b.dx < w) && Calyx.scan k n q ⟨0,b.word,b.cost⟩

variable {h g : Block} {f l : Surface}

theorem scalar_ok (k w : ℕ) (l : ℤ) : Exact k w (scalar l) (fun _ _ => (l:ℝ)) := by
  intro hw
  refine ⟨[l],?_,?_,?_,fun x y Z W _ _ => ?_⟩
  · rw [pack,pack,mul_zero,add_zero];rfl
  · simp [mass,scalar]
  · simp [Fits]
  · simp [eval,scalar,point]

theorem Exact.congr (hf : Exact k w h f) (he : ∀ x y, f x y = l x y) : Exact k w h l :=
  (funext (fun x => funext (he x)) : f = l) ▸ hf

theorem Exact.scale (hf : Exact k w h f) (c : ℤ) :
    Exact k w (h.scale c) (fun x y => c*f x y) := by
  intro hw
  obtain ⟨p,hp,hm,hs,hv⟩ := hf hw
  refine ⟨mul c p,?_,?_,fits_scale hs c,fun x y Z W hz hr => ?_⟩
  · rw [Mask.pack_mul,hp];rfl
  · rw [Density.mass_mul,Block.scale,Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  · rw [eval_scale,hv x y Z W hz hr,Block.scale]
    push_cast
    ring

theorem Exact.times (hf : Exact k w h f) (hl : Exact k w g l) :
    Exact k w (h.times g) (fun x y => f x y*l x y) := by
  intro hw
  change 2*(h.dx+g.dx) < w at hw
  rw [mul_add] at hw
  obtain ⟨p,hp,hm,hs,hv⟩ := hf (by omega)
  obtain ⟨q,hq,hn,ht,hu⟩ := hl (by omega)
  refine ⟨prod p q,?_,?_,?_,fun x y Z W hz hr => ?_⟩
  · rw [Mask.pack_prod,hp,hq];rfl
  · exact (Density.mass_prod _ _).trans
      (mul_le_mul hm hn (Density.mass_pos _) ((Density.mass_pos _).trans hm))
  · rw [Block.times,mul_add]
    exact fits_prod hs ht hw
  · rw [show eval w Z W 0 (prod p q) = _ from eval_prod hs ht hw Z W,
      hv x y Z W hz hr,hu x y Z W hz hr,Block.times]
    simp only [pow_add,Complex.ofReal_mul]
    ring

end
end VortexM2.Cedar
