import VortexM2.PrismClip

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Ridge (prec Box Frame Enclosed pp)
local notation "R" => (prec:ℝ)
variable {D S : Box} {i j l h : ℕ} {c q : ℝ}

theorem peak_limit (hd : Frame D c a) (hs : Frame S q b)
    (ha : 1000000 ≤ D.a) (hb : 1000000 ≤ S.a) :
    peak D S ≤ 1+prec^4/(2*1000000*1000000) := by
  have hh : D.b ≤ prec := by exact_mod_cast hd.hi
  have hg : S.b ≤ prec := by exact_mod_cast hs.hi
  apply Nat.add_le_add_left
  have hn : far D.a D.b S.a S.b ≤ prec := max_le
    ((Nat.sub_le _ _).trans hh) ((Nat.sub_le _ _).trans hg)
  have he := Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hb
  refine (Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.mul_le_mul_left prec hn) 2)).trans ?_
  rw [show (prec*prec)^2 = prec^4 by decide]
  exact Nat.div_le_div_left he (by decide)

theorem roof_limit (hd : Frame D c a) (hs : Frame S q b) :
    top D S ≤ prec*(2*prec+2*prec) ∧ far D.u D.v S.u S.v ≤ 2*prec := by
  have hh : D.v ≤ 2*prec := by exact_mod_cast hd.edge
  have hg : S.v ≤ 2*prec := by exact_mod_cast hs.edge
  have hl : D.u ≤ 2*prec := by exact_mod_cast hd.angle.1.trans hd.angle_le
  have hr : S.u ≤ 2*prec := by exact_mod_cast hs.angle.1.trans hs.angle_le
  have ht {i j : ℕ} (hi : i ≤ 2*prec) (hj : j ≤ 2*prec) :
      Ridge.corner i j ≤ prec*(2*prec+2*prec) :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add hi hj))
  exact ⟨max_le (max_le (ht hl hr) (ht hl hg)) (max_le (ht hh hr) (ht hh hg)),
    max_le ((Nat.sub_le _ _).trans hh) ((Nat.sub_le _ _).trans hg)⟩

theorem upper_limit (hd : Frame D c a) (hs : Frame S q b)
    (ha : 1000000 ≤ D.a) (hb : 1000000 ≤ S.a) (hh : h ≤ prec^2) :
    upper D S h < 2^256 := by
  have ht := peak_limit hd hs ha hb
  obtain ⟨hk,hf⟩ := roof_limit hd hs
  unfold upper prod
  dsimp only
  refine lt_of_le_of_lt (max_le_max (Nat.add_le_add
    (Nat.mul_le_mul ht (Nat.add_le_add ht (Nat.mul_le_mul_left _ hk)))
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hf) _))
    (Nat.mul_le_mul hh (max_le_max hh (Nat.mul_le_mul_left _ (Nat.add_le_add ht hk))))) ?_
  decide

theorem lower_pos (D S : Box) (hl : 0 < l) : 0 < lower D S l :=
  lt_of_lt_of_le (Nat.mul_pos hl (lt_of_lt_of_le hl (le_max_left _ _))) (le_max_right _ _)

end
end VortexM2.Prism
