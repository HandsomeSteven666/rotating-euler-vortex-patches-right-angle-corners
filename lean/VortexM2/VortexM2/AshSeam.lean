import VortexM2.AshJump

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

variable {w v : Packet} {ε δ : ℝ}

def delta (w v : Packet) (k : ℕ) (x : ℝ) (p : Bool) :=
  (w k p).q x-(v k p).q x

def term (m k : ℕ) (d x : ℝ) (w v : Packet) :=
  (flux m k d x (delta w v k x false+delta w v k x true)).re

def correction (m : ℕ) (d x : ℝ) (w v : Packet) :=
  ∑ k ∈ Finset.range m, term m k d x w v

def seam (m : ℕ) (F : ℝ → ℝ) (d x : ℝ) (w v : Packet) (ε : ℝ) :=
  ∀ k < m, ∀ p, cost m k F d x p (w k p) (v k p) ≤ ε

def branch (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) (w : Packet) :=
  (traceAt m k F d x false (w k false)+traceAt m k F d x true (w k true)).re

theorem branch_error (hg : Maple.Graph m P F M) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc Clover.floor (Clover.ceiling d)) (hk : k < m)
    (he : seam m F d x w v ε) :
    |branch m k F d x w-branch m k F d x v-term m k d x w v| ≤ 2*(ε*2^15) := by
  have hh := jump hg hd hx k false (he k hk false)
  have hl := jump hg hd hx k true (he k hk true)
  rw [branch,branch,term,← Complex.sub_re,← Complex.sub_re,add_sub_add_comm,flux,mul_add,
    add_sub_add_comm,two_mul]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add hh hl))

theorem seam_error (hg : Maple.Graph m P F M) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc Clover.floor (Clover.ceiling d)) (he : seam m F d x w v ε) :
    |value m F w d x-value m F v d x-correction m d x w v| ≤ m*(2*(ε*2^15)) := by
  change |(∑ k ∈ Finset.range m, branch m k F d x w)-
    (∑ k ∈ Finset.range m, branch m k F d x v)-correction m d x w v| ≤ _
  rw [correction,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun _ hk => branch_error hg hd hx (Finset.mem_range.mp hk) he)).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem seam_exact (m : ℕ) (F : ℝ → ℝ) (d x : ℝ)
    (he : ∀ k < m, ∀ p, (w k p).p x = (v k p).p x) : seam m F d x w v 0 := by
  intro k hk p
  rw [cost,he k hk p,sub_self,mul_zero,norm_zero]

end
end VortexM2.Ash
