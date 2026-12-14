import VortexM2.MotionRow

open Set MeasureTheory Filter
namespace VortexM2.Motion
open Sector Low
noncomputable section
variable {m : ℕ} {r s d t y u z a b M : ℝ} {G H : ℝ → ℝ} {c : List ℚ} {x : E}

theorem lead_size (hm : 2 ≤ m) (hc : Small c) (hx : x ∈ region)
    {d : PhaseInterval} (hd : 0 < (d:ℝ)) (v : E) :
    |(d:ℝ)*lead m (graph c x) v d| ≤ 310*‖v‖ := by
  obtain ⟨hi,he⟩ := identity hm hc hx hd v
  obtain ⟨hj,hb⟩ := base_int (d := d) ⟨hd,d.2.2⟩
  have hh := dominated (M := ‖v‖) hi hj (by
    filter_upwards [regular_ae d] with s hs
    exact point_base hm hc hx hd v hs)
  have hl := zero_lt_one.trans_le (endpointWeight_ge_one d hd)
  have hn := den_pos (d := d) ⟨hd,d.2.2⟩
  rw [he,abs_mul,abs_of_pos (show 0 < 4*Real.pi*den d by positivity)] at hh
  rw [abs_mul,abs_of_pos hd]
  apply le_of_mul_le_mul_left _ (show 0 < 4*Real.pi*d*endpointWeight d by positivity)
  unfold den at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hb (norm_nonneg v)]

theorem lead_diff (hm : 2 ≤ m) (hc : Small c) (hx : x ∈ region)
    {d : PhaseInterval} (hd : 0 < (d:ℝ)) (v : E) :
    |lead m (graph c x) v d - principal m c v d| ≤ 260*radius34*budget*‖v‖ := by
  obtain ⟨hi,he⟩ := identity hm hc hx hd v
  obtain ⟨hj,hf⟩ := identity hm hc mem hd v
  obtain ⟨hk,hb⟩ := roof_int (d := d) ⟨hd,d.2.2⟩
  have hs : Integrable (fun s => signal m (graph c x) v d s - signal m (graph c 0) v d s) μ :=
    hi.sub hj
  have hh := dominated (M := ‖v‖) hs hk (by
    have hn : ∀ᵐ s ∂μ, s ≠ Real.pi := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [regular_ae d,hn] with s h hne
    have hh := Move.of_graph hc hx ⟨hd,d.2.2⟩ h
    exact (point hm hh ((Low.direction v).bd _ h.1) (norm_eval d v)).trans
      (mul_le_mul_of_nonneg_left (priced hm hh (lt_of_le_of_ne h.1.2 hne)) (norm_nonneg v)))
  have hp := den_pos (d := d) ⟨hd,d.2.2⟩
  have h0 : 0 < 4*Real.pi*den d := by positivity
  rw [integral_sub hi hj,he,hf,← mul_sub,abs_mul,abs_of_pos h0] at hh
  apply le_of_mul_le_mul_left _ h0
  exact hh.trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg v)).trans_eq
    (by ring))

#print axioms lead_diff

end
end VortexM2.Motion
