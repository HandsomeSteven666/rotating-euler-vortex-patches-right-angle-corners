import VortexM2.CalyxLogs

open Filter Set
namespace VortexM2.Calyx
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

structure Chart where
  lo : ℤ
  hi : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Chart.time (q : Chart) (u : ℝ) :=
  ((q.lo:ℝ)+q.hi+(q.hi-q.lo:ℝ)*u)/2^111

def In (q : Chart) (t : ℝ) := t ∈ Icc ((q.lo:ℝ)/2^110) ((q.hi:ℝ)/2^110)

theorem hit {q : Chart} (ht : In q t) : ∃ y ∈ Icc (-1:ℝ) 1, q.time y = t := by
  have hh : t ∈ Icc ((q.lo:ℝ)/2^110)
      ((q.lo:ℝ)/2^110+(((q.hi:ℝ)/2^110)-((q.lo:ℝ)/2^110))) := by
    rw [add_sub_cancel]
    exact ht
  obtain ⟨y,hy,he⟩ := PanelTrace.locate_hit (sub_nonneg.mpr (ht.1.trans ht.2)) hh
  refine ⟨y,hy,?_⟩
  rw [← he,PanelTrace.locate,Chart.time]
  ring

def mix (a b y : ℝ) := (1-y)/2*a+(1+y)/2*b

theorem mix_bound (hy : y ∈ Icc (-1:ℝ) 1) (ha : |a| ≤ c) (hb : |b| ≤ c) :
    |mix a b y| ≤ c := by
  rw [mix]
  refine (abs_add_le _ _).trans ?_
  have hu : 0 ≤ (1-y)/2 := by linarith only [hy.2]
  have hv : 0 ≤ (1+y)/2 := by linarith only [hy.1]
  rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha hu)
    (mul_le_mul_of_nonneg_left hb hv)).trans_eq (by ring)

def gap (q : Chart) (i : ℕ) (u : ℝ) :=
  place i (arg q.a q.b u)-1-q.time u

structure Align (q : Chart) (i j : ℕ) : Prop where
  width : 1/4 ≤ edge (i+1)-edge i
  left : |arg q.a q.b (-1)| ≤ 1
  right : |arg q.a q.b 1| ≤ 1
  start : |gap q i (-1)| ≤ 1/2^104
  finish : |gap q i 1| ≤ 1/2^104
  first : position j (q.time (-1)) = arg q.c q.d (-1)
  last : position j (q.time 1) = arg q.c q.d 1

variable {q : Chart}

theorem Align.mem (h : Align q i j) (hy : y ∈ Icc (-1:ℝ) 1) :
    arg q.a q.b y ∈ Icc (-1:ℝ) 1 := by
  have he := mix_bound hy h.left h.right
  rw [show mix (arg q.a q.b (-1)) (arg q.a q.b 1) y = arg q.a q.b y by unfold mix arg;ring] at he
  exact abs_le.mp he

theorem Align.local_time (h : Align q i j) (y : ℝ) :
    position j (q.time y) = arg q.c q.d y := by
  have he := congrArg₂ (fun a b => mix a b y) h.first h.last
  change mix _ _ y = mix _ _ y at he
  convert he using 1
  · unfold mix position Chart.time
    ring
  · unfold mix arg
    ring

theorem Align.near (h : Align q i j) (hy : y ∈ Icc (-1:ℝ) 1) (ht : q.time y = place i x-1) :
    |x-arg q.a q.b y| ≤ 1/2^100 := by
  have hh := mix_bound hy h.start h.finish
  have he : mix (gap q i (-1)) (gap q i 1) y = gap q i y := by
    unfold mix gap place PanelTrace.locate arg Chart.time
    ring
  rw [he,gap,ht,sub_sub_sub_cancel_right] at hh
  have heq : place i (arg q.a q.b y)-place i x =
      (edge (i+1)-edge i)/2*(arg q.a q.b y-x) := by
    simp only [place,PanelTrace.locate,Graded.windows,BoundaryLog.Grid.width]
    ring
  rw [heq,abs_mul,abs_of_pos (by linarith only [h.width] :
    0 < (edge (i+1)-edge i)/2),abs_sub_comm] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right h.width (abs_nonneg (x-arg q.a q.b y))]

end
end VortexM2.Calyx
