import VortexM2.ReachTube

open Set MeasureTheory Filter
namespace VortexM2.Reach
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v w ρ R : ℝ} {U : ℂ}

variable {o : ℝ}

def shift (k i : ℕ) := i - k*20 + k*125

def splice (d : ℝ) (k i : ℕ) :=
  if i ≤ k*20 then ramp d 20 i else ramp d 125 (shift k i)

theorem front (d : ℝ) (hi : i ≤ k*20) : splice d k i = ramp d 20 i := if_pos hi

theorem back (d : ℝ) (hi : k*20 ≤ i) : splice d k i = ramp d 125 (shift k i) := by
  rcases hi.eq_or_lt with he|he
  · subst i
    rw [front _ le_rfl,shift,Nat.sub_self,zero_add,ramp_node (by decide : 0 < 20),
      ramp_node (by decide : 0 < 125)]
  exact if_neg (not_le.mpr he)

theorem splice_mono (hd : 0 < d) (k : ℕ) : Monotone (splice d k) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < k*20
  · rw [front d hi.le,front d hi]
    exact ramp_mono hd (by decide : 0 < 20) (Nat.le_succ i)
  rw [back d (by omega : k*20 ≤ i),back d (by omega : k*20 ≤ i+1)]
  exact ramp_mono hd (by decide : 0 < 125) (by unfold shift; omega)

def stop (k n : ℕ) := k*20+n*125

theorem splice_end (d : ℝ) (k n : ℕ) : splice d k (stop k n) = pad d*2^(k+n) := by
  rw [back d (by unfold stop;omega : k*20 ≤ stop k n),
    show shift k (stop k n) = (k+n)*125 by unfold shift stop;omega,
    ramp_node (by decide : 0 < 125)]

def panelGrid (hd : 0 < d) (k n : ℕ) (ha : min (o+pad d) b = a)
    (hb : b ≤ o+pad d*2^(k+n)) : Grid a b where
  count := stop k n
  edge i := min (o+splice d k i) b
  start := by rw [front d (Nat.zero_le _),ramp_zero,ha]
  stop := by rw [splice_end,min_eq_right hb]
  order := fun _ _ hij => min_le_min_right _ (add_le_add le_rfl (splice_mono hd k hij))

def Step (q : Grid a b) (o H : ℝ) :=
  ∀ i, 0 < q.width i →
    (20*q.width i ≤ q.edge i-o ∧ q.edge (i+1)-o ≤ H) ∨ 125*q.width i ≤ q.edge i-o

theorem splice_step (hd : 0 < d) (k i : ℕ) :
    (20*(splice d k (i+1)-splice d k i) ≤ splice d k i ∧ splice d k (i+1) ≤ pad d*2^k)
      ∨ 125*(splice d k (i+1)-splice d k i) ≤ splice d k i := by
  rcases lt_or_ge i (k*20) with hi|hi
  · left
    rw [front d hi.le,front d hi]
    constructor
    · simpa only [Nat.cast_ofNat] using ramp_rate hd (by decide : 0 < 20) i
    exact (ramp_mono hd (by decide : 0 < 20) hi).trans_eq (ramp_node (by decide : 0 < 20) d k)
  right
  rw [back d hi,back d (by omega : k*20 ≤ i+1),show shift k (i+1) = shift k i+1 by
    unfold shift;omega]
  simpa only [Nat.cast_ofNat] using ramp_rate hd (by decide : 0 < 125) (shift k i)

theorem rate (hd : 0 < d) (k n : ℕ) (ha : min (o+pad d) b = a)
    (hb : b ≤ o+pad d*2^(k+n)) :
    Step (panelGrid hd k n ha hb) o (pad d*2^k) := by
  intro i hi
  simp only [Grid.width,panelGrid] at hi ⊢
  have hs : o+splice d k i ≤ b := by
    by_contra! h
    rw [min_eq_right h.le] at hi
    exact (not_lt.mpr (min_le_right _ _)) (sub_pos.mp hi)
  rw [min_eq_left hs,add_sub_cancel_left]
  have hv := min_le_left (o+splice d k (i+1)) b
  rcases splice_step hd k i with ⟨he,hf⟩|he
  · exact Or.inl ⟨by linarith only [hv,he],by linarith only [hf,hv]⟩
  exact Or.inr (by linarith only [hv,he])

end
end VortexM2.Reach
