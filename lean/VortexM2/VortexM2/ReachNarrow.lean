import VortexM2.ReachDisc

open Set MeasureTheory Filter
namespace VortexM2.Reach
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v w ρ R : ℝ} {U : ℂ}

open Moments (mid)

def narrow (hd : d ∈ Ioc 0 Real.pi) : Grids d :=
  ⟨reflected (lowerGrid hd.1 (by decide : 0 < 10)),
    upperGrid hd.1 (by decide : 0 < 10)⟩

theorem local_fine (q : Grid a b) (hs : d ≤ 1/3072) (hb : b ≤ top d)
    (hw : ∀ i < q.count, 0 < q.width i →
      10*q.width i ≤ room d (mid (q.edge i) (q.width i))) : Fine d q := by
  intro i hi hh
  have hu := (midpoint (a:=q.edge i) hh.le).2
  rw [q.last] at hu
  have he := hu.trans ((q.right hi).trans (hb.trans (min_le_left _ _)))
  exact Or.inl ⟨by linarith only [he,hs],by linarith only [hw i hi hh]⟩

theorem narrow_fine (hd : d ∈ Ioc 0 Real.pi) (hs : d ≤ 1/3072) :
    Fine d (narrow hd).first ∧ Fine d (narrow hd).second := by
  have hn : 0 < 10 := by decide
  have ht := trim hd
  constructor
  · let q := lowerGrid hd.1 hn
    have he : q.Rate 0 10 := rise_rate hd.1 hn (half_start hd.1) (half_end hn d)
    apply local_fine (reflected q) hs (ht.left.le.trans (ht.right.trans ht.inside))
    intro i hi hh
    simpa only [Nat.cast_ofNat] using reflect_width q he hi hh
  let q := upperGrid hd.1 hn
  have he : q.Rate d 10 := rise_rate hd.1 hn (upper_start hd.1) (upper_end hd.1 hn)
  apply local_fine q hs le_rfl
  intro i hi hh
  have hu := (midpoint (a:=q.edge i) hh.le).1
  have hv := he i hi hh
  norm_num only [Nat.cast_ofNat] at hv
  exact le_min (by linarith only [hu,hv,hd.1]) ((hv.trans (sub_le_sub hu le_rfl)).trans
    (le_abs_self _))

theorem narrow_size (hd : d ∈ Ioc 0 Real.pi) :
    (narrow hd).first.count+(narrow hd).second.count = 2450 := rfl

end
end VortexM2.Reach
