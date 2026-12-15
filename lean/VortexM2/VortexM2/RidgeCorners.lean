import VortexM2.RidgeFrame

open Set MeasureTheory
namespace VortexM2.Ridge
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)
local notation "U" => (unit:ℝ)
local notation "L" => (base:ℝ)
variable {D S : Box} {c k : ℝ}

theorem cross_edge {l r : ℝ} (h : x ∈ Icc l r) (y : ℝ) :
    cross x y ≤ max (cross l y) (cross r y) := by
  rcases le_total P y with h1|h1
  · apply le_max_of_le_left
    unfold cross
    linarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h1)]
  apply le_max_of_le_right
  unfold cross
  linarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h1)]

theorem edge2 (x : ℝ) (h : Frame S k b) :
    cross x k ≤ max (cross x S.u) (cross x S.v) := by
  have he (y : ℝ) : cross x y = cross y x := by unfold cross; ring
  simp_rw [he]
  exact cross_edge h.angle _

theorem corner_le (i j : ℕ) : cross i j ≤ (corner i j:ℝ) := by
  rw [corner,cross]
  rw [sub_le_iff_le_add]
  exact_mod_cast (show prec*(i+j) ≤ prec*(i+j)-i*j + i*j by omega)

def roof (D S : Box) := max (max (corner D.u S.u) (corner D.u S.v))
  (max (corner D.v S.u) (corner D.v S.v))

theorem roof_le (h : Frame D c a) (g : Frame S k b) :
    cross c k ≤ (roof D S:ℝ) := by
  unfold roof
  push_cast
  have hx (i : ℕ) := (edge2 i g).trans (max_le_max (corner_le i S.u) (corner_le i S.v))
  exact (cross_edge h.angle k).trans (max_le_max (hx _) (hx _))

theorem abs_le_max (h : Frame D c a) (g : Frame S k b) :
    |a-b| ≤ ((max (D.b-S.a) (S.b-D.a) : ℕ):ℝ) := by
  have hn (p q : ℕ) : (p:ℝ) - q ≤ ↑(p-q) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show p ≤ p-q+q by omega)
  rw [Nat.cast_max,abs_le]
  constructor
  · linarith only [h.expo.1,g.expo.2,(hn S.b D.a).trans
      (le_max_right (↑(D.b-S.a):ℝ) (↑(S.b-D.a):ℝ))]
  exact (sub_le_sub h.expo.2 g.expo.1).trans ((hn D.b S.a).trans (le_max_left _ _))

theorem H_le (h : Frame D c a) (g : Frame S k b) :
    H c a k b ≤ ceiling D S := by
  have he : (a-b)^2 ≤ (↑(max (D.b-S.a) (S.b-D.a)):ℝ)^2 :=
    (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (abs_le_max h g) 2)
  change _ ≤ ((prec^2*(max (D.b-S.a) (S.b-D.a))^2 + 2*D.b*S.b*roof D S : ℕ):ℝ)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact add_le_add (mul_le_mul_of_nonneg_left he (sq_nonneg _)) ((mul_le_mul_of_nonneg_left (roof_le h g)
    (mul_nonneg (mul_nonneg two_pos.le h.pos.le) g.pos.le)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h.expo.2 (by norm_num : (0:ℝ) ≤ 2)) g.expo.2
      g.pos.le (by positivity)) (Nat.cast_nonneg _)))

end
end VortexM2.Ridge
