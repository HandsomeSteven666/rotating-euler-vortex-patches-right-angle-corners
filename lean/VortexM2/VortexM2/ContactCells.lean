import VortexM2.ContactSlope
import VortexM2.WorkedCell

open Set MeasureTheory
namespace VortexM2.Cell
open Band Sector Source
noncomputable section
variable {m : ℕ} {a c d t x y : ℝ} {G : ℝ → ℝ}
open VortexM2.Contact

/-- A proof tree may refine a coarse cell, retaining only strictly positive
budgets at the leaves. The original decimal budgets are used at its root. -/
inductive Evidence (m : ℕ) : ℝ → ℝ → ℕ → ℕ → Prop
  | values {a c l h} : Mixed m a c l h → Evidence m a c l h
  | slopes {a c l h} : Window (score m false) a c → Window (score m true) a c →
      Evidence m a c l h
  | split {a c x l h i j k n} : x ∈ Ioo a c →
      Evidence m a x (i+1) (j+1) → Evidence m x c (k+1) (n+1) → Evidence m a c l h

theorem covered {l h : ℕ} (hm : 1 ≤ m) (e : Evidence m a c l h)
    (ha : 0 < a) (hc : c ≤ Real.pi) (hr : 7*c ≤ 10*a)
    (hl : 0 < l) (hh : 0 < h) (hd : d ∈ Icc a c) : Signs m d := by
  induction e with
  | values he => exact mixed hm ha hc hr hl hh he hd
  | slopes he hf =>
    exact score_signs ⟨ha.trans_le hd.1,hd.2.trans hc⟩ (window_ok ha he d hd) (window_ok ha hf d hd)
  | @split a c x _ _ _ _ _ _ hx _ _ ih ij =>
    rcases le_total d x with hx'|hx'
    · exact ih ha (hx.2.le.trans hc) (by linarith [hx.2]) (by omega) (by omega) ⟨hd.1,hx'⟩
    exact ij (ha.trans hx.1) hc (by linarith [hx.1]) (by omega) (by omega) ⟨hx',hd.2⟩

def Row (m u k : ℕ) :=
  Evidence m (left (mesh m) u) (last (mesh m) k) (lower k) (upper k)

theorem worked_row (e : Worked.Integrals) : Row 8 Worked.idx Worked.row :=
  .values (Worked.exported e)

def Cells (m : ℕ) : Prop := ∀ u k, Record (mesh m) u k → Row m u k

theorem mesh_ok (hm : 1 ≤ m) (e : Cells m) (hd : d ∈ Icc (Real.exp (-20)) Real.pi) :
    Signs m d := by
  obtain ⟨u,k,hr,h⟩ := cover m hd
  obtain ⟨ha,hc⟩ := ratio (verified m) hr
  exact covered hm (e _ _ hr) ha (min_le_left _ _) hc hr.lo hr.hi h

#print axioms mesh_ok
#print axioms worked_row

end
end VortexM2.Cell
