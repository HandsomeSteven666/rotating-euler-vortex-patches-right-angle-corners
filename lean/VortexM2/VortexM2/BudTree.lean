import VortexM2.SepalModels

open Filter Set
namespace VortexM2.Bud
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def scalar (a : ℤ) : Block := ⟨0,a,(a.natAbs:ℤ)⟩

theorem scalar_ok (k : ℕ) (a : ℤ) : Exact k (scalar a) (fun _ => (a:ℝ)) := by
  refine ⟨[a],?_,?_,fun x z _ => ?_⟩
  · rw [Mask.pack,Mask.pack,mul_zero,add_zero];rfl
  · simp [Density.mass,scalar]
  · simp [Disk.value,scalar]

def left (n : ℕ) (p : Poly) := p.take (2^n)
def right (n : ℕ) (p : Poly) := p.drop (2^n)

def series (v : ℕ → ℝ) : ℕ → Poly → ℝ
  | 0, p => p.headD 0
  | n+1, p => series v n (left n p)+v n*series v n (right n p)

def weight : ℕ → Poly → ℤ
  | 0, p => (p.headD 0).natAbs
  | n+1, p => weight n (left n p)+weight n (right n p)

def folded (k : ℕ) (s : ℤ) (v : ℕ → Block) : ℕ → Poly → Block
  | 0, p => scalar (p.headD 0)
  | n+1, p => Block.plus k ((folded k s v n (left n p)).scale s)
      ((v n).times (folded k s v n (right n p)))

theorem folded_ok {v : ℕ → Block} {f : ℕ → ℝ → ℝ} {l : ℤ}
    (hv : ∀ j, Exact k (v j) (fun x => l*f j x)) (n : ℕ) (p : Poly) :
    Exact k (folded k l v n p) (fun x => (l:ℝ)^n*series (fun j => f j x) n p) := by
  induction n generalizing p with
  | zero =>
    rw [folded]
    exact (scalar_ok _ _).congr (by intro x; simp [series])
  | succ n ih =>
    rw [folded]
    apply (((ih (left n p)).scale l).plus ((hv n).times (ih (right n p)))).congr
    intro x
    rw [series,pow_succ]
    ring

theorem weight_pos (n : ℕ) (p : Poly) : 0 ≤ (weight n p:ℝ) := by
  induction n generalizing p with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight,Int.cast_add]
    exact add_nonneg (ih _) (ih _)

theorem size {v : ℕ → ℝ} (hv : ∀ j < n, |v j| ≤ 2) (p : Poly) :
    |series v n p| ≤ 2^n*(weight n p:ℝ) := by
  induction n generalizing p with
  | zero => simp [series,weight]
  | succ n ih =>
    have hh := fun j (h : j < n) => hv j (by omega)
    rw [series,weight,Int.cast_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have he := mul_le_mul (hv n (by omega)) (ih hh (right n p)) (abs_nonneg _) (by norm_num)
    rw [pow_succ]
    linarith only [he,ih hh (left n p),abs_nonneg (series v n (left n p))]

end
end VortexM2.Bud
