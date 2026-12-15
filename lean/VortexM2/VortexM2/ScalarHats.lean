import VortexM2.ScalarPair

open Set MeasureTheory Filter
namespace VortexM2.Scalar
open FiniteCert HatMesh
noncomputable section
variable {g : HatMesh} {k : ℕ} {s u x y : ℝ} {d : Data} {w : Array ℤ}

/-- A missing right wing at the final knot has exactly zero width. -/
def piece (g : HatMesh) (k : ℕ) (rev : Bool) : ℝ → ℝ :=
  if k < 128 then
    if rev then wing (g.knot (k+1)) (g.knot k)
    else wing (g.knot k) (g.knot (k+1))
  else fun _ => 0

theorem left_range (g : HatMesh) (hk : k < 128) : g.knot k ∈ Icc (0:ℝ) 1 :=
  ⟨g.start.symm.le.trans (g.mono (Nat.zero_le _) hk.le),
    (g.mono hk.le le_rfl).trans g.stop.le⟩

theorem piece_int (g : HatMesh) (k : ℕ) (rev : Bool) :
    Integrable (piece g k rev) phaseMeasure := by
  by_cases hk : k < 128
  · have hr := g.knot_range ⟨k,hk⟩
    cases rev
    · rw [piece,if_pos hk,if_neg (by decide : false ≠ true)]
      exact wing_int (left_range g hk) hr (g.inc _ hk).ne
    · rw [piece,if_pos hk,if_pos rfl]
      exact wing_int hr (left_range g hk) (g.inc _ hk).ne'
  rw [piece,if_neg hk]
  exact integrable_zero _ _ _

theorem piece_eq (g : HatMesh) (hk : k < 128) (rev : Bool) (f : WeightedBanach) :
    pair (piece g k rev) f = halfAvg g k rev f := by
  have hr := g.knot_range ⟨k,hk⟩
  cases rev
  · rw [piece,if_pos hk,if_neg (by decide : false ≠ true)]
    exact (wing_pair (left_range g hk) hr (g.inc _ hk).ne f).symm
  · rw [piece,if_pos hk,if_pos rfl,← wing_pair hr (left_range g hk) (g.inc _ hk).ne' f,halfAvg]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [show side g k true t = path (g.knot (k+1)) (g.knot k) t by
      simp only [side,if_true,path]; ring]

variable (G : Grid d w)

def hats (G : Grid d w) (i : Idx) (s : ℝ) :=
  (width w i + width w (i.val+1))⁻¹ *
    (width w i * piece G.mesh i false s + width w (i.val+1) * piece G.mesh (i.val+1) true s)

theorem hats_int (i : Idx) : Integrable (hats G i) phaseMeasure :=
  (((piece_int G.mesh i false).const_mul _).add
    ((piece_int G.mesh (i.val+1) true).const_mul _)).const_mul _

theorem hats_eq (i : Idx) (f : WeightedBanach) : pair (hats G i) f = avg G f i := by
  unfold hats
  rw [pair_const,pair_add ((piece_int G.mesh i false).const_mul _)
    ((piece_int G.mesh (i.val+1) true).const_mul _),pair_const,pair_const,
    piece_eq G.mesh i.isLt,avg,inv_mul_eq_div]
  by_cases h : i.val+1 < 128
  · rw [piece_eq G.mesh h]
  have he : width w (i.val+1) = 0 := by simp [width,Array.getD,G.len,h]
  rw [he,zero_mul,zero_mul]

end
end VortexM2.Scalar
