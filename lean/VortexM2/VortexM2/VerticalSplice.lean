import VortexM2.VerticalScalar

open Set MeasureTheory Filter
namespace VortexM2.Vertical
open Source Band Sector
noncomputable section
variable {m : ℕ} {M κ d s r t y x : ℝ} {G : ℝ → ℝ}

def splice (m : ℕ) (d t : ℝ) (p : ℝ × ℝ) :=
  if p.2 ≤ t/2 then 2*first m t p.2
  else if p.2 ≤ t then gain m d p.1 t p.2 - debit m d p.1 t p.2 + 2*mid m t p.2
  else gain m d p.1 t p.2 + 2*last m t p.2

theorem select_int {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}
    {v : α → ℝ} {c : ℝ} (hv : Measurable v) (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x => if v x ≤ c then f x else g x) ν := by
  have hs := measurableSet_le hv (measurable_const (a := c))
  apply ((hf.indicator hs).add (hg.indicator hs.compl)).congr
  refine ae_of_all _ (fun x => ?_)
  by_cases h : v x ≤ c <;> simp [Set.indicator,h]

theorem vertical_int (m : ℕ) (h : reg d s) (t a b : ℝ) :
    IntervalIntegrable (fun y => splice m d t (s,y)) volume a b := by
  rw [intervalIntegrable_iff]
  have ha := (fc m t).intervalIntegrable (μ := volume) a b
  have hb := (mc m t).intervalIntegrable (μ := volume) a b
  have hc := (ec m t).intervalIntegrable (μ := volume) a b
  have hg := (gc m t h).intervalIntegrable (μ := volume) a b
  have hd := (dc m t h).intervalIntegrable (μ := volume) a b
  exact select_int measurable_id (ha.def'.const_mul 2)
    (select_int measurable_id ((hg.def'.sub hd.def').add (hb.def'.const_mul 2))
      (hg.def'.add (hc.def'.const_mul 2)))

theorem on_piece {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (he : EqOn f g (Ioc a b)) :
    (∫ y in a..b, f y) = ∫ y in a..b, g y := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_fun measurableSet_Ioc he

theorem col_pos (hm : 1 ≤ m) (ht : 0 < t) (h : reg d s) (hx : 0 < x) :
    0 < ∫ y in (0:ℝ)..x, splice m d t (s,y) := by
  have h0 := half_pos ht
  have hi := vertical_int m h t
  have h1 (u : ℝ) (hu : 0 < u) (hu' : u ≤ t/2) :
      (∫ y in (0:ℝ)..u, splice m d t (s,y)) = 2*(∫ y in (0:ℝ)..u, first m t y) := by
    rw [← intervalIntegral.integral_const_mul]
    exact on_piece hu.le (fun _ hy => if_pos (hy.2.trans hu'))
  have h2 (u : ℝ) (hu : u ∈ Icc (t/2) t) :
      (∫ y in (t/2)..u, splice m d t (s,y)) =
      (∫ y in (t/2)..u, gain m d s t y - debit m d s t y) +
      2*(∫ y in (t/2)..u, mid m t y) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      (((gc m t h).sub (dc m t h)).intervalIntegrable _ _)
      (((mc m t).intervalIntegrable _ _).const_mul _)]
    exact on_piece hu.1 (fun y hy => by simp [splice,hy.1.not_le,hy.2.trans hu.2])
  rcases le_total x (t/2) with hx'|hx'
  · rw [h1 x hx hx']
    exact mul_pos two_pos (first_pos hm ht hx)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (t/2)) (hi _ _),h1 _ h0 le_rfl]
  rcases le_total x t with hx''|hx''
  · rw [h2 x ⟨hx',hx''⟩]
    have hh : 0 ≤ ∫ y in (t/2)..x, gain m d s t y - debit m d s t y :=
      intervalIntegral.integral_nonneg hx' (fun _ hy => sub_nonneg.mpr
        (gain_le hm ht h ⟨hy.1,hy.2.trans hx''⟩))
    linarith only [hh,mid_pos hm ht ⟨hx',hx''⟩]
  have h3 : (∫ y in t..x, splice m d t (s,y)) =
      (∫ y in t..x, gain m d s t y) + 2*(rest m t x - rest m t t) := by
    rw [← last_total hm t t x,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((gc m t h).intervalIntegrable _ _)
        (((ec m t).intervalIntegrable _ _).const_mul _)]
    exact on_piece hx'' (fun y hy => by
      simp [splice,hy.1.not_le,show ¬y ≤ t/2 by linarith [hy.1]])
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (t/2) t) (hi _ _),
    h2 t ⟨by linarith,le_rfl⟩,h3]
  linarith only [mid_total hm ht,rest_pos hm ht x,gain_late hm ht h hx'']
#print axioms col_pos

end
end VortexM2.Vertical
