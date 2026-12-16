import VortexM2.PrismAngle

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Ridge (prec Box Frame Enclosed pp)
local notation "R" => (prec:ℝ)
variable {D S : Box} {i j l h : ℕ} {c q : ℝ}

open Ridge (coord val cross)

def combine (x y z : ℝ) := x*(x+2*y)+(R*z)^2

theorem combine_mono (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : x ≤ a) (hb : y ≤ b) (hc : z ≤ c) : combine x y z ≤ combine a b c :=
  add_le_add (mul_le_mul ha (add_le_add ha (mul_le_mul_of_nonneg_left hb two_pos.le))
    (by positivity) (hx.trans ha)) (pow_le_pow_left₀ (mul_nonneg pp.le hz)
    (mul_le_mul_of_nonneg_left hc pp.le) _)

theorem product_id (d t s y : ℝ) :
    let x := R^2 * kernelDminus d t s y
    let z := R^2 * kernelDplus d t s y
    let a := vertical (val t) (val y)
    let b := cross (coord d) (coord s)
    x + z = 2*(a+b) ∧ x*z = combine a b |coord d-coord s| := by
  dsimp only
  rw [vertical_id,angle_id,kernelDminus,kernelDplus,Real.cos_add,Real.cos_sub]
  constructor
  · ring
  rw [combine,mul_pow,sq_abs,coord,coord]
  generalize Real.cosh (t-y) = w
  linear_combination -(R^4 * (Real.sin d)^2) * (Real.sin_sq_add_cos_sq s) -
    (R^4*(1-(Real.cos s)^2)) * (Real.sin_sq_add_cos_sq d)

theorem raw_product (h : Enclosed D d t) (g : Enclosed S s y) (ha : 0 < D.a) (hb : 0 < S.a) :
    let x := R^2 * kernelDminus d t s y
    let z := R^2 * kernelDplus d t s y
    x + z ∈ Icc (↑(2*(valley D S+bottom D S)):ℝ) ↑(2*(peak D S+top D S)) ∧
    x*z ∈ Icc (prod (valley D S) (bottom D S) (near D.u D.v S.u S.v):ℝ)
         (prod (peak D S) (top D S) (far D.u D.v S.u S.v)) := by
  have ht := climb h g ha hb
  have hk := cross_bounds h g
  dsimp only
  rw [(product_id d t s y).1,(product_id d t s y).2]
  unfold prod
  push_cast
  exact ⟨⟨mul_le_mul_of_nonneg_left (add_le_add ht.1 hk.1) two_pos.le,
    mul_le_mul_of_nonneg_left (add_le_add ht.2 hk.2) two_pos.le⟩,
    combine_mono (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      ht.1 hk.1 (near_le h.angle g.angle),
    combine_mono ((Nat.cast_nonneg _).trans ht.1) ((Nat.cast_nonneg _).trans hk.1)
      (abs_nonneg _) ht.2 hk.2 (far_ge h.angle g.angle)⟩

end
end VortexM2.Prism
