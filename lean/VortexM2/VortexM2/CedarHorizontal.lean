import VortexM2.CedarBound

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

theorem fits_line (hp : i+p.length ≤ 2*a+1) : Fits w (2*a) i p := by
  induction p generalizing i with
  | nil => trivial
  | cons l p ih =>
    rw [List.length_cons] at hp
    rw [Fits]
    exact ⟨fun _ => (Nat.mod_le _ _).trans (by omega),ih (by omega)⟩

theorem eval_line (hp : i+p.length ≤ w) (Z W : ℂ) :
    eval w Z W i p = Z^i*Disk.value p Z := by
  induction p generalizing i with
  | nil => simp [eval,Disk.value]
  | cons l p ih =>
    rw [List.length_cons] at hp
    have hi : i < w := by omega
    rw [eval,Disk.value,ih (by omega),point,Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi,
      pow_zero,mul_one,pow_succ]
    ring

def horizontal (b : Frond.Block) : Block := ⟨b.offset,0,b.word,b.cost⟩

theorem horizontal_ok {h : Frond.Block} {f : ℝ → ℝ}
    (hs : pack k p = h.word) (hm : mass p ≤ h.cost) (hn : p.length ≤ 2*h.offset+1)
    (hv : ∀ x z, Circle x z → Disk.value p z = z^h.offset*(f x:ℂ)) :
    Exact k w (horizontal h) (fun x _ => f x) := by
  intro hw
  change 2*h.offset < w at hw
  refine ⟨p,hs,hm,fits_line (by simp [horizontal,hn]),fun x y z u hz _ => ?_⟩
  rw [eval_line (by omega : 0+p.length ≤ w),hv x z hz,horizontal,pow_zero,pow_zero,one_mul,mul_one]

theorem length_add (hp : p.length ≤ n) (hq : q.length ≤ n) : (add p q).length ≤ n := by
  induction p generalizing n q with
  | nil => simpa only [add] using hq
  | cons l p ih =>
    cases q with
    | nil => simpa only [add] using hp
    | cons r q =>
      rw [List.length_cons] at hp hq
      rw [add,List.length_cons]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (n:=n-1) (by omega) (by omega)) (by omega))

theorem delay_len (a : ℕ) (p : Poly) : (delay a p).length = a+p.length := by
  induction a with
  | zero => simp [delay]
  | succ a ih => rw [delay,List.length_cons,ih];omega

theorem stream_len (hl : i+p.length ≤ a+1) : (Frond.stream a i p).length ≤ 2*a+1 := by
  induction p generalizing i with
  | nil => simp [Frond.stream]
  | cons l p ih =>
    rw [List.length_cons] at hl
    rw [Frond.stream,Frond.pair]
    apply length_add _ (ih (by omega))
    apply length_add <;> rw [delay_len,List.length_singleton] <;> omega

theorem ladder_len (i : ℕ) : (Frond.ladder i).length = 2*i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Frond.ladder,List.length_cons,List.length_cons,ih];omega

theorem grad_len (hl : i+p.length ≤ a+1) : (Frond.grad a i p).length ≤ 2*a+1 := by
  induction p generalizing i with
  | nil => simp [Frond.grad]
  | cons l p ih =>
    rw [List.length_cons] at hl
    rw [Frond.grad]
    apply length_add _ (ih (by omega))
    rw [mul,List.length_map,delay_len,ladder_len]
    omega

end
end VortexM2.Cedar
