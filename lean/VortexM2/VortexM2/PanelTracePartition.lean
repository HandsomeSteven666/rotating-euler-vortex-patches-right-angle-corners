import VortexM2.PanelTraceSpectrum

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

def locate (a h x : ℝ) := a+h*((x+1)/2)

theorem locate_range (hh : 0 ≤ h) (hx : x ∈ Icc (-1:ℝ) 1) :
    locate a h x ∈ Icc a (a+h) := by
  unfold locate
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hx.1 hh,mul_le_mul_of_nonneg_left hx.2 hh]

theorem locate_hit (hh : 0 ≤ h) (hl : L ∈ Icc a (a+h)) :
    ∃ x ∈ Icc (-1:ℝ) 1, locate a h x = L := by
  rcases hh.eq_or_lt with he|hp
  · refine ⟨0,by constructor <;> norm_num,?_⟩
    unfold locate
    rw [← he,zero_mul]
    linarith only [hl.1,hl.2,he]
  have hv : (L-a)/h ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hl.1) hp.le,
    (div_le_one hp).mpr (by linarith only [hl.2])⟩
  refine ⟨2*((L-a)/h)-1,⟨by linarith only [hv.1],by linarith only [hv.2]⟩,?_⟩
  unfold locate
  field_simp
  ring

theorem edge_hit (f : ℕ → ℝ) (hn : 0 < n) (hl : L ∈ Icc (f 0) (f n)) :
    ∃ i < n, L ∈ Icc (f i) (f (i+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_total (f n) L with h|h
    · exact ⟨n,by omega,h,hl.2⟩
    by_cases hz : n = 0
    · subst n;exact ⟨0,by decide,hl⟩
    obtain ⟨i,hi,he⟩ := ih (by omega) ⟨hl.1,h⟩
    exact ⟨i,by omega,he⟩

theorem cover (q : Grid 1 128) (hl : L ∈ Icc (1:ℝ) 128) :
    ∃ i < q.count, ∃ x ∈ Icc (-1:ℝ) 1, locate (q.edge i) (q.width i) x = L := by
  have hn : 0 < q.count := by
    by_contra! h
    have hh := q.stop
    rw [Nat.eq_zero_of_le_zero h,q.start] at hh
    norm_num at hh
  obtain ⟨i,hi,he⟩ := edge_hit q.edge hn (show L ∈ Icc (q.edge 0) (q.edge q.count)
    by rwa [q.start,q.stop])
  rw [← q.last i] at he
  exact ⟨i,hi,locate_hit (q.step i) he⟩

theorem locate_mem (q : Grid 1 128) (hj : j < q.count) (hx : x ∈ Icc (-1:ℝ) 1) :
    locate (q.edge j) (q.width j) x ∈ Icc (1:ℝ) 128 := by
  have ht := locate_range (a:=q.edge j) (q.step j) hx
  rw [q.last] at ht
  exact ⟨(q.left j).trans ht.1,ht.2.trans (q.right hj)⟩

end
end VortexM2.PanelTrace
