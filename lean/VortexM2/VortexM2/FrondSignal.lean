import VortexM2.FrondEngine

open Filter
namespace VortexM2.Frond
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (prod mass mass_pos)
open Disk (value)
open Mask (pack radix)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {H J : ℝ → ℂ} {b₀ c₀ : Pair} {v₀ : Block}

theorem Exact.congr (hf : Exact k v₀ F) (he : ∀ x, F x = G x) : Exact k v₀ G :=
  (funext he : F = G) ▸ hf

structure Represents (b : Pair) (a : ℝ) (H : ℝ → ℂ) : Prop where
  re : Exact field b.re (fun x => a*(H x).re)
  im : Exact field b.im (fun x => a*(H x).im)

theorem Represents.times (hp : Represents b₀ a H) (hq : Represents c₀ b J) :
    Represents (b₀.times c₀) (a*b) (fun x => H x*J x) := by
  constructor
  · apply ((hp.re.times hq.re).plus ((hp.im.times hq.im).scale (-1))).congr
    intro x
    rw [Complex.mul_re]
    push_cast
    ring
  · apply ((hp.re.times hq.im).plus (hp.im.times hq.re)).congr
    intro x
    rw [Complex.mul_im]
    ring

theorem length (n w : ℕ) : (Graded.unpack n w).length ≤ n := by
  induction n generalizing w with
  | zero => simp [Graded.unpack]
  | succ n ih =>
    rw [Graded.unpack]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

def approx (w : ℕ) (x : ℝ) := (Sap.terms 0 (lift w)).eval x / 2^86
def signal (a b : ℕ) (x : ℝ) : ℂ := ⟨approx a x,approx b x⟩

theorem component_ok (w : ℕ) : Exact field (component w) (fun x => 2^87*approx w x) := by
  apply (exact_cheb field (D:=64) (length 65 w)).congr
  intro x
  unfold approx lift
  ring

theorem pair_ok (a b : ℕ) : Represents (pairOf a b) (2^87) (signal a b) :=
  ⟨component_ok a,component_ok b⟩

def center (p : List ℕ) (j : ℕ) := signal (p.getD (4*j) 0) (p.getD (4*j+1) 0)
def pole (p : List ℕ) (j : ℕ) := signal (p.getD (4*j+2) 0) (p.getD (4*j+3) 0)
def mode (p : List ℕ) (j n : ℕ) (x : ℝ) := center p j x * pole p j x^(n+1)
def trace (p : List ℕ) (m n : ℕ) (x : ℝ) := ∑ j ∈ Finset.range m, (mode p j n x).re

theorem mode_ok (p : List ℕ) (j n : ℕ) :
    Represents ((read p j).mode n) ((2^87:ℝ)^(n+2)) (mode p j n) := by
  have hp : Represents (read p j).center (2^87) (center p j) := pair_ok _ _
  have hq : Represents (read p j).pole (2^87) (pole p j) := pair_ok _ _
  induction n with
  | zero =>
    rw [Branch.mode,show (2^87:ℝ)^(0+2) = 2^87*2^87 by ring]
    rw [show mode p j 0 = fun x => center p j x*pole p j x by funext x;rw [mode,zero_add,pow_one]]
    exact hp.times hq
  | succ n ih =>
    have he : mode p j (n+1) = fun x => mode p j n x*pole p j x := by
      funext x
      rw [mode,pow_succ _ (n+1),mode,mul_assoc]
    rw [Branch.mode,he,pow_succ (2^87:ℝ) (n+2)]
    exact ih.times hq

theorem trace_ok (p : List ℕ) (m n : ℕ) :
    Exact field (collect p n m) (fun x => (2^87:ℝ)^(n+2)*trace p m n x) := by
  induction m with
  | zero => exact ⟨[],rfl,le_rfl,fun x z _ => by simp [value,trace]⟩
  | succ m ih =>
    apply (ih.plus (mode_ok p m n).re).congr
    intro x
    rw [trace,trace,Finset.sum_range_succ,mul_add]

end
end VortexM2.Frond
