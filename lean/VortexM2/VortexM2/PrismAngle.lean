import VortexM2.PrismDistance

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Ridge (prec Box Frame Enclosed pp)
local notation "R" => (prec:ℝ)
variable {D S : Box} {i j l h : ℕ} {c q : ℝ}

open Ridge (cross coord val)

theorem angle_corner (hi : (i:ℝ) ≤ 2*R) (hj : (j:ℝ) ≤ 2*R) :
    (Ridge.corner i j:ℝ) = cross i j := by
  have he : (i:ℝ)*j ≤ R*(i+j) := by
    linarith only [mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) i),
      mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) j)]
  have ht : i*j ≤ prec*(i+j) := by exact_mod_cast he
  rw [Ridge.corner,Nat.cast_sub ht,cross]
  push_cast
  rfl

theorem cross_min (h : x ∈ Icc a b) (y : ℝ) :
    min (cross a y) (cross b y) ≤ cross x y := by
  rcases le_total R y with h1|h1
  · apply min_le_of_right_le
    unfold cross
    linarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h1)]
  apply min_le_of_left_le
  unfold cross
  linarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h1)]

theorem cross_bounds (h : Frame D c a) (g : Frame S q b) :
    cross c q ∈ Icc (bottom D S:ℝ) (top D S) := by
  refine ⟨?_,Ridge.roof_le h g⟩
  have hf (x : ℝ) : min (cross x S.u) (cross x S.v) ≤ cross x q := by
    simp_rw [show ∀ y : ℝ, cross x y = cross y x by intro y;unfold cross;ring]
    exact cross_min g.angle _
  unfold bottom
  have h₁ := h.angle.1.trans h.angle_le
  have h₂ := g.angle.1.trans g.angle_le
  simp only [Nat.cast_min,angle_corner h₁ h₂,angle_corner h₁ g.edge,angle_corner h.edge h₂,
    angle_corner h.edge g.edge]
  exact (min_le_min (hf _) (hf _)).trans (cross_min h.angle q)

theorem angle_id (s d : ℝ) :
    cross (coord d) (coord s) = R^2*(1-Real.cos s*Real.cos d) := by
  unfold cross coord
  ring

theorem vertical_id (t y : ℝ) :
    vertical (val t) (val y) = R^2*(Real.cosh (t-y)-1) := by
  rw [vertical,val,val,Real.cosh_eq,neg_sub,Real.exp_sub,Real.exp_sub,Real.exp_neg,Real.exp_neg]
  have hp := pp
  field_simp
  ring

end
end VortexM2.Prism
