import VortexM2.GinkgoRestore

open Filter Set
namespace VortexM2.Ginkgo
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Laurel (point band)
def witness (j : ℕ) (z : Tile) (y : ℝ) (T : ℂ) : Witness :=
  ⟨fun t => Laurel.scale j (Flax.coord (band j) t) (z.d.val (Flax.coord (band j) t) y),
   fun t => Hazel.adjust (Real.exp t) T (z.h.val (Flax.coord (band j) t) y)⟩

theorem variation (j : ℕ) (h : Pair) (t y : ℝ) :
    HasDerivAt (fun s => h.val (Flax.coord (band j) s) y)
      (velocity j h (Flax.coord (band j) t) y) t := by
  let q := band j
  have hd : HasDerivAt (fun s => (Flax.coord q s+1)/2) (16/(q.span:ℝ)) t := by
    have hq : HasDerivAt (Flax.coord q) (32/(q.span:ℝ)) t := by
      simpa [Flax.coord] using ((((hasDerivAt_id' t).const_mul (32:ℝ)).sub_const
        (q.mid:ℝ)).div_const (q.span:ℝ))
    convert (hq.add_const 1).div_const 2 using 1
    ring
  have hf := (h.derive ((Flax.coord q t+1)/2) y).scomp t hd
  have he (s : ℝ) : coord ((Flax.coord q s+1)/2) = Flax.coord q s := by rw [coord];ring
  simp only [Function.comp_def,he,Complex.real_smul] at hf
  push_cast at hf
  unfold velocity weight
  unfold q at hf
  exact hf

theorem inverse (j : ℕ) (x : ℝ) : Flax.tau (band j) (Flax.coord (band j) x) = x := by
  rw [Flax.tau,Flax.coord,mul_div_cancel₀ _ (Laurel.pos j).ne']
  ring

theorem derivatives (j : ℕ) (z : Tile) (t y : ℝ) (T : ℂ) :
    let x := Flax.coord (band j) t
    HasDerivAt (witness j z y T).p (Laurel.scale j (Flax.coord (band j) t)
      (Laurel.diff j (z.d.val x y) (velocity j z.d x y))) t ∧
    HasDerivAt (witness j z y T).q
      (Hazel.adjust (Real.exp t) T (z.h.val x y+velocity j z.h x y)) t := by
  have hx := (Real.hasDerivAt_exp t).ofReal_comp
  dsimp only
  constructor
  · by_cases hj : j = 7
    · have hn : (Real.exp t:ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos t).ne'
      simp only [witness,Laurel.scale,Laurel.diff,if_pos hj,point,Flax.step,inverse]
      convert (variation j z.d t y).div hx hn using 1
      field_simp [hn]
      ring
    simp only [witness,Laurel.scale,Laurel.diff,if_neg hj]
    exact variation j z.d t y
  convert (hx.neg.mul_const T).mul (variation j z.h t y) using 1
  rw [Hazel.adjust,mul_add]

theorem coordinate (j : ℕ) (x : ℝ) : Flax.coord (band j) (Flax.tau (band j) x) = x := by
  rw [Flax.coord,Flax.tau]
  have hn := Laurel.pos j
  field_simp

theorem inside (j : ℕ) (hx : t ∈ Icc (Flax.lo (band j)) (Flax.hi (band j))) :
    Flax.coord (band j) t ∈ Icc (-1:ℝ) 1 := by
  obtain ⟨hl,hr⟩ := hx
  rw [Flax.lo,Flax.tau] at hl
  rw [Flax.hi,Flax.tau] at hr
  rw [Flax.coord]
  exact ⟨(le_div_iff₀ (Laurel.pos j)).mpr (by linarith only [hl]),
    (div_le_iff₀ (Laurel.pos j)).mpr (by linarith only [hr])⟩

end
end VortexM2.Ginkgo
