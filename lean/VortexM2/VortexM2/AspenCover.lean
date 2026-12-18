import VortexM2.AspenVector

open Filter Set
namespace VortexM2.Aspen
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Stem (code rate poly evaluated coeff frequency unit)
open Bud (scalar scalar_ok)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Grove (angle)
open Sap (time)

def window (i : ℕ) (t : ℝ) :=
  (i < 10 ∧ t ∈ Icc (knot i) (knot (i+1))) ∨ (i = 10 ∧ tail t)

theorem locate (hn : 1 ≤ n) (ht : t ∈ Icc (0:ℝ) (knot n)) :
    ∃ i < n, t ∈ Icc (knot i) (knot (i+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt (knot n) t with h|h
    · exact ⟨n,by omega,h,ht.2⟩
    have hp : 1 ≤ n := by
      have hf : n ≠ 0 := by
        rintro rfl
        exact (not_lt.mpr ht.1) h
      omega
    obtain ⟨i,hi,hv⟩ := ih hp ⟨ht.1,h.le⟩
    exact ⟨i,by omega,hv⟩

theorem cover (ht : t ∈ Icc (0:ℝ) 192) : ∃ i, window i t := by
  rcases le_or_gt 128 t with h|h
  · exact ⟨10,Or.inr ⟨rfl,h,ht.2⟩⟩
  have hh : knot 10 = 128 := by norm_num [knot]
  obtain ⟨i,hi,hv⟩ := locate (by decide : 1 ≤ 10) (show t ∈ Icc (0:ℝ) (knot 10)
    by rw [hh];exact ⟨ht.1,h.le⟩)
  exact ⟨i,Or.inl ⟨hi,hv⟩⟩

theorem log_floor (hx : Clover.floor ≤ x) : -Real.log x ≤ 80*Real.log 2 := by
  have hh := Real.log_le_log Clover.floor_pos hx
  rw [Clover.floor,one_div,Real.log_inv,Real.log_pow] at hh
  push_cast at hh
  linarith only [hh]

theorem time_angle (L : ℝ) : time (Limit.angle L) = L-1 := by
  rw [time,Limit.angle,Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

theorem time_scale (hd : 0 < d) (hx : 0 < x) : time (d*x) = time d-Real.log x := by
  rw [time,time,Real.log_mul hd.ne' hx.ne']
  ring

theorem range (hl : L ∈ Icc (1:ℝ) 128)
    (hx : x ∈ Icc Clover.floor (Clover.ceiling (Limit.angle L))) :
    time (Limit.angle L*x) ∈ Icc (0:ℝ) 183 := by
  have hd := Limit.angle_phase hl.1
  refine ⟨Sap.time_nonneg (Clover.within hd hx),?_⟩
  rw [time_scale hd.1 (Clover.floor_pos.trans_le hx.1),time_angle]
  linarith only [hl.2,log_floor hx.1,Real.log_two_lt_d9]

theorem points (hi : i < 10) (hy : y ∈ Icc (-1:ℝ) 1)
    (hx : x ∈ Icc Clover.floor (Clover.ceiling (Limit.angle (place i y)))) :
    let d := Limit.angle (place i y)
    (∃ j < 10, window j (time d)) ∧ (∃ k, window k (time (d*x))) := by
  have hl : place i y ∈ Icc (1:ℝ) 128 := PanelTrace.locate_mem Graded.windows hi hy
  have ht : time (Limit.angle (place i y)) ∈ Icc (0:ℝ) (knot 10) := by
    rw [time_angle,show knot 10 = 128 by norm_num [knot]]
    constructor <;> linarith only [hl.1,hl.2]
  obtain ⟨j,hj,hv⟩ := locate (by decide : 1 ≤ 10) ht
  exact ⟨⟨j,hj,Or.inl ⟨hj,hv⟩⟩,cover (Icc_subset_Icc le_rfl (by norm_num) (range hl hx))⟩

end
end VortexM2.Aspen
