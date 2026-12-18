import VortexM2.CanopyCodes

open Set MeasureTheory Filter
namespace VortexM2.ShortFit
noncomputable section
open Sector RootGrid

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F G : ℝ → ℝ} {A : Wall.Poly}
variable {p : List ℤ} {α : ℤ}

def Preserved (n : ℕ) (F : ℝ → ℝ) := ∀ x, interp n F x = F x

theorem Preserved.add (hf : Preserved n F) (hg : Preserved n G) :
    Preserved n (fun x => F x+G x) := by
  intro x
  change _ = F x+G x
  rw [Hol.weights,← hf x,← hg x,Hol.weights,Hol.weights,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _

theorem Preserved.scale (hf : Preserved n F) (a : ℝ) :
    Preserved n (fun x => a*F x) := by
  intro x
  change _ = a*F x
  rw [Hol.weights,← hf x,Hol.weights,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem product (hm : m+k < n) : Preserved n (fun x => x^m*chebEval k x) := by
  induction m generalizing k with
  | zero =>
    intro x
    simp only [pow_zero,one_mul]
    exact exact_low (by omega) x
  | succ m ih =>
    cases k with
    | zero =>
      have hf := ih (k:=1) (by omega)
      simpa only [chebEval,pow_succ,mul_one] using hf
    | succ k =>
      have hf := ((ih (k:=k+2) (by omega)).add (ih (k:=k) (by omega))).scale (1/2)
      have he : (fun x : ℝ => x^(m+1)*chebEval (k+1) x) =
          (fun x => (1/2)*(x^m*chebEval (k+2) x+x^m*chebEval k x)) := by
        funext x
        rw [chebEval,pow_succ]
        ring
      rwa [he]

def value : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::p, x => (a:ℝ)/2^96 + x*value p x

theorem exact_aux (hp : k+p.length ≤ n) :
    Preserved n (fun x => x^k*value p x) := by
  induction p generalizing k with
  | nil => intro x; simp [Hol.weights,value]
  | cons a p ih =>
    rw [List.length_cons] at hp
    have hv := ((product (k:=0) (m:=k) (n:=n) (by omega)).scale ((a:ℝ)/2^96)).add
      (ih (k:=k+1) (by omega))
    have he : (fun x : ℝ => x^k*value (a::p) x) =
        (fun x => (a:ℝ)/2^96*(x^k*chebEval 0 x)+x^(k+1)*value p x) := by
      funext x
      rw [value,chebEval,pow_succ]
      ring
    rwa [he]

theorem value_exact (hp : p.length ≤ n) : Preserved n (value p) := by
  simpa only [pow_zero,one_mul] using exact_aux (p:=p) (n:=n) (k:=0) (by omega)

end
end VortexM2.ShortFit
