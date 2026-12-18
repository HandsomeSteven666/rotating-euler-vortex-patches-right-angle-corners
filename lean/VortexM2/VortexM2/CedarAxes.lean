import VortexM2.CedarHorizontal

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

theorem along_x (k w : ℕ) (hp : p.length ≤ a+1) :
    Exact k w (horizontal (Frond.cheb k a p)) (fun x _ => 2*(terms 0 p).eval x) := by
  have hh : 0+p.length ≤ a+1 := by simpa using hp
  exact horizontal_ok (p:=Frond.stream a 0 p) (Frond.encode k a 0 p)
    (Frond.size a 0 p) (stream_len hh) (fun _ _ hz => Frond.real hz hh)

theorem derivative_x (hk : 0 < k) (w : ℕ) (hp : p.length ≤ a+1) :
    Exact k w (horizontal (Frond.derivBlock k a p))
      (fun x _ => (terms 0 p).derivative.eval x) := by
  have hh : 0+p.length ≤ a+1 := by simpa using hp
  exact horizontal_ok (p:=Frond.grad a 0 p) (Frond.grad_encode hk a 0 p)
    (Frond.grad_mass a 0 p) (grad_len hh) (fun _ _ hz => Frond.grad_real hz hh)

def stretch (w : ℕ) : Poly → Poly
  | [] => []
  | a::p => add [a] (delay w (stretch w p))

theorem pack_stretch (k w : ℕ) (p : Poly) : pack k (stretch w p) = pack (k*w) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [stretch,Mask.pack_add,Frond.pack_delay,ih,Frond.bump_eq,pack,pack,pack,mul_zero,add_zero,
      Mask.radix,Mask.radix,pow_mul]
    push_cast
    rfl

theorem mass_stretch (w : ℕ) (p : Poly) : mass (stretch w p) ≤ mass p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [stretch]
    refine (Density.mass_add _ _).trans ?_
    rw [Frond.mass_delay,mass,mass,mass,add_zero]
    exact add_le_add le_rfl ih

theorem fits_stretch (hw : 0 < w) (p : Poly) : Fits w 0 0 (stretch w p) := by
  induction p with
  | nil => trivial
  | cons a p ih =>
    rw [stretch]
    apply fits_add (by simp [Fits])
    apply fits_delay
    exact fits_shift ih (j:=w) (b:=0) (by simp) hw

theorem eval_stretch (hw : 0 < w) (p : Poly) (Z W : ℂ) :
    eval w Z W 0 (stretch w p) = Disk.value p W := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [stretch,eval_add,eval_delay,
      eval_shift (fits_stretch hw p) (j:=w) (b:=0) (by simp) hw,ih,Disk.value]
    simp [eval,point,Nat.div_self hw,mul_comm]

def vertical (b : Frond.Block) : Block := ⟨0,b.offset,b.word,b.cost⟩

theorem vertical_ok {h : Frond.Block} {f : ℝ → ℝ} (hf : Frond.Exact (k*w) h f) :
    Exact k w (vertical h) (fun _ y => f y) := by
  intro hw
  have hu : 0 < w := by simpa [vertical] using hw
  obtain ⟨p,hp,hm,hv⟩ := hf
  refine ⟨stretch w p,(pack_stretch _ _ _).trans hp,(mass_stretch _ _).trans hm,
    ?_,fun x y z u _ hy => ?_⟩
  · simpa only [vertical,mul_zero] using fits_stretch hu p
  rw [eval_stretch hu,hv y u hy,vertical,pow_zero,one_mul]

theorem along_y (k w : ℕ) (hp : p.length ≤ a+1) :
    Exact k w (vertical (Frond.cheb (k*w) a p)) (fun _ y => 2*(terms 0 p).eval y) :=
  vertical_ok (Frond.exact_cheb _ hp)

end
end VortexM2.Cedar
