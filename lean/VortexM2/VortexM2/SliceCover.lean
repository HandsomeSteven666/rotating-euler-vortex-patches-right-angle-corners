import VortexM2.SliceData
import VortexM2.CertifiedMesh

namespace VortexM2.Slice
open Set FiniteCert
noncomputable section

inductive Member : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | head {n a t} : Member (n+1) a t a (t%base)
  | tail {n a t u v} :
      Member n (a+width (t%base)) (t/base) u v → Member (n+1) a t u v

def InBlock (k a v : ℕ) : Prop :=
  let p := table.getD k (0,0)
  Member p.1 0 p.2 a v

private theorem cover_scan {k n a t : ℕ} {x : ℝ} (h : scan k n a t = true)
    (hn : 0 < n) (hl : a ≤ x) (hr : x ≤ unit) :
    ∃ u v, Member n a t u v ∧ safe k v = true ∧
      x ∈ Icc (u:ℝ) ((u + width v : ℕ) : ℝ) := by
  induction n generalizing a t with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases le_or_gt x ((a+width (t%base) : ℕ) : ℝ) with hx | hx
    · exact ⟨a,_,.head,h.1,hl,hx⟩
    have hp : 0 < n := by
      by_contra! hh
      have ht := h.2
      rw [Nat.eq_zero_of_le_zero hh,scan,Bool.and_eq_true,beq_iff_eq] at ht
      rw [ht.1] at hx
      exact (not_lt_of_ge hr) hx
    obtain ⟨u,v,hv,hh⟩ := ih h.2 hp hx.le
    exact ⟨u,v,.tail hv,hh⟩

def mesh : HatMesh := M2.mesh_ok.mesh

def rel (k : ℕ) (x : PhaseInterval) : ℝ :=
  (hatCoord x - mesh.knot k) / (mesh.knot (k+1) - mesh.knot k) * unit

def Within (k a v : ℕ) (x : PhaseInterval) : Prop :=
  rel k x ∈ Icc (a:ℝ) ((a+width v : ℕ) : ℝ)

theorem cover {k : ℕ} (hk : k < 128) (x : PhaseInterval)
    (hx : hatCoord x ∈ Icc (mesh.knot k) (mesh.knot (k+1))) :
    ∃ a v, InBlock k a v ∧ Within k a v x ∧
      (tau v : ℝ)/10^6 ≤ height M2.d k ∧ (57/2500:ℝ) ≤ (lo v : ℝ)/10^6 ∧
      (hi v : ℝ)/10^6 ≤ 2/5 := by
  have hc := entry checked k hk
  simp only [validAt,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hp := sub_pos.mpr (mesh.inc k hk)
  have hn : (↑(0:ℕ) : ℝ) ≤ rel k x := by
    rw [Nat.cast_zero]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hp.le) (Nat.cast_nonneg _)
  have hb : rel k x ≤ unit :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) ((div_le_one hp).mpr (sub_le_sub_right hx.2 _))
  obtain ⟨u,v,hv,hs,hi'⟩ := cover_scan hc.2 hc.1 hn hb
  simp only [safe,decide_eq_true_eq,Int.ofNat_eq_coe] at hs
  refine ⟨u,v,hv,hi',?_,?_,?_⟩
  · apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 10^6)
    change (tau v:ℝ) ≤ (m2Envelope6.getD k 0 : ℝ)
    exact_mod_cast hs.2.1
  · have hl : (22800:ℝ) ≤ lo v := by exact_mod_cast hs.2.2.1
    linarith only [hl]
  · have hu : (hi v : ℝ) ≤ 400000 := by exact_mod_cast hs.2.2.2.2
    linarith only [hu]

#print axioms cover
end
end VortexM2.Slice
