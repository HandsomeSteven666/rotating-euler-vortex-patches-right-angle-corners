import VortexM2.DescentDirection

open Set Filter Topology
namespace VortexM2.Descent
noncomputable section
variable {X : Type*} [MetricSpace X] {x y z : X} {a : X → ℝ}
open FiniteCert
local notation "E" => WeightedBanach
variable {A D : Op} {F : E → E} {w v : E}

def energy (F : E → E) (w : E) := 20000 * ‖F w‖

theorem improve {t : ℝ} (ht : t ∈ Ioo 0 1) (hp : F w ≠ 0)
    (hv : D v = -F w) (hk : ‖v‖ ≤ 18880*‖F w‖)
    (he : ‖F (w + t • v) - F w - D (t • v)‖ ≤ 1/500000 * ‖t • v‖) :
    dist w (w+t • v) + energy F (w+t • v) < energy F w := by
  have ht0 := ht.1
  have ht1 := sub_pos.mpr ht.2
  have hi : F (w + t • v) - F w - D (t • v) =
      F (w + t • v) - (1-t) • F w := by
    rw [map_smul,hv,smul_neg,sub_smul (1:ℝ) t (F w),one_smul ℝ (F w)]
    abel
  rw [hi,norm_smul t v,Real.norm_eq_abs,abs_of_pos ht0] at he
  have hn := norm_add_le (F (w+t • v) - (1-t) • F w) ((1-t) • F w)
  rw [sub_add_cancel,norm_smul (1-t) (F w),Real.norm_eq_abs,abs_of_pos ht1] at hn
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul t v,Real.norm_eq_abs,abs_of_pos ht0]
  unfold energy
  linarith only [hn,he,mul_le_mul_of_nonneg_left hk ht0.le,mul_pos ht0 (norm_pos_iff.mpr hp)]

theorem step {S : Set E} (hs : S ∈ 𝓝 w) (hf : HasFDerivAt F D w) (hp : F w ≠ 0)
    (hv : D v = -F w) (hk : ‖v‖ ≤ 18880*‖F w‖) :
    ∃ y ∈ S, dist w y + energy F y < energy F w := by
  have hl : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,zero_smul] using (continuousWithinAt_id (x := (0:ℝ)) (s := Ioi 0) |>.tendsto.smul
      (tendsto_const_nhds (x := v)))
  have hx : Tendsto (fun t : ℝ => w + t • v) (𝓝[>] 0) (𝓝 w) := by
    simpa only [add_zero] using hl.const_add w
  have hε : (0:ℝ) < 1/500000 := by norm_num
  have hb := hl.eventually ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hf).bound hε)
  have ht' : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hy' : ∀ᶠ t : ℝ in 𝓝[>] 0, w + t • v ∈ S := hx hs
  obtain ⟨t,⟨ht,hy⟩,he⟩ := ((ht'.and hy').and hb).exists
  exact ⟨_,hy,improve ht hp hv hk he⟩

end
end VortexM2.Descent
