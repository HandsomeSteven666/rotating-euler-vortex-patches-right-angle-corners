import VortexM2.SlicePrefix

/-! A version of the local interpolation test using truncated source integrals.
The denominator is cleared before interval evaluation. An exact local test
remains available wherever it is cheaper. -/
namespace VortexM2.Prefix
open Set Slice FiniteCert HatMesh
noncomputable section

def ReducedLocal (k a v : ℕ) : Prop :=
  ∀ d : PhaseInterval, Within k a v d →
    tol < |reducedB d| ∧ (lo v:ℝ)/10^6 + tol ≤ |reducedB d| ∧
    |reducedB d| + tol ≤ (hi v:ℝ)/10^6 ∧
    ∀ f : WeightedBanach,
      let y := (mesh.J (values f)).1 d
      |reducedS f d + reducedB d * y| + tol * (‖f‖ + |y|) ≤
        (|reducedB d|-tol) * ((tau v:ℝ)/10^6 * ‖f‖)

theorem divide {B S b s ε u r y : ℝ} (hB : |B-b| ≤ ε) (hS : |S-s| ≤ ε*u)
    (hp : ε < |b|) (hr : 0 ≤ r)
    (h : |s + b*y| + ε*(u+|y|) ≤ (|b|-ε)*r) :
    |-(B⁻¹)*S-y| ≤ r := by
  have hlo : |b|-ε ≤ |B| := by
    have hh := abs_sub_abs_le_abs_sub b B
    rw [abs_sub_comm b B] at hh
    linarith
  have hn := (sub_pos.mpr hp).trans_le hlo
  have he : |S+B*y| ≤ (|b|-ε)*r := by
    rw [show S+B*y = s+b*y + ((S-s)+(B-b)*y) by ring]
    have hh : |(B-b)*y| ≤ ε*|y| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hB (abs_nonneg y)
    rw [mul_add] at h
    exact (abs_add_le _ _).trans ((add_le_add le_rfl ((abs_add_le _ _).trans
      (add_le_add hS hh))).trans h)
  rw [show -(B⁻¹)*S-y = -(S+B*y)/B by field_simp [(abs_pos.mp hn)]; ring,
    abs_div,abs_neg,div_le_iff₀ hn,mul_comm r]
  exact he.trans (mul_le_mul_of_nonneg_right hlo hr)

theorem ReducedLocal.exact {k a v : ℕ} (h : ReducedLocal k a v) (hk : 0 < k) (hk' : k < 128) :
    Local k a v := by
  intro d hd
  have hw := wide_cell hk hk' hd
  obtain ⟨hp,hl,hu,he⟩ := h d hd
  have hb := truncB hw
  constructor
  · have hh := abs_sub_abs_le_abs_sub (oldCenter_multiplierMap d) (reducedB d)
    have hh' := abs_sub_abs_le_abs_sub (reducedB d) (oldCenter_multiplierMap d)
    rw [abs_sub_comm (reducedB d)] at hh'
    exact ⟨by linarith,by linarith⟩
  · intro f
    exact divide hb (truncS hw f) hp (by positivity) (he f)

structure Rows : Prop where
  slices : ∀ k < 128, ∀ a v, InBlock k a v → Local k a v ∨ (0 < k ∧ ReducedLocal k a v)
  entries : ∀ i, (∑ k : Idx, |values (mesh.J (unitVec k)) i - C M2.d i k|) ≤ rad M2.d i
  density : ∀ f, Encloses M2.d (values f) (avg M2.mesh_ok f) (delta M2.d) ‖f‖

theorem Rows.full (h : Rows) : RowInputs :=
  ⟨fun k hk a v hv => (h.slices k hk a v hv).elim id (fun hr => hr.2.exact hr.1 hk),
    h.entries,h.density⟩

#print axioms Rows.full
end
end VortexM2.Prefix
