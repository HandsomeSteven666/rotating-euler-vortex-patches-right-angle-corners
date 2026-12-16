import VortexM2.GlobalQGrid

open Set MeasureTheory Filter
namespace VortexM2.GlobalQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Fine (scale scale_pos)
variable {k n j : ℕ} {A L : Poly} {c : List ℕ}

variable {i w : ℕ} {h : ℝ}

theorem width_error (hw : Grid a h m k w) (hi : i < m) (l : Fin 32) :
    |(h-(w:ℝ)/scale/m)*(i+Fine.node l)| ≤ tol*a/2 := by
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hi
  have hn := Fine.node_mem l
  have hh : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
  have hu := (add_le_add (le_refl (i:ℝ)) hn.2).trans hh
  have he : (h-(w:ℝ)/scale/m)*(m:ℝ) = m*h-(w:ℝ)/scale := by
    rw [sub_mul,div_mul_cancel₀ _ hm.ne',mul_comm h]
  rw [abs_mul,abs_of_nonneg (add_nonneg (Nat.cast_nonneg i) hn.1)]
  refine (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans ?_
  rw [← abs_of_pos hm,← abs_mul,abs_of_pos hm,he]
  exact hw.width

theorem place_close (hw : Grid a h m k w) (hi : i < m) (l : Fin 32) :
    Close (point a h i l) (place k w m i l) := by
  have ht := point_range hw hi l
  have hb : 2/(scale:ℝ) ≤ tol*a/2 := le_trans (by norm_num [tol,Tail.cut,scale] :
    (2:ℝ)/scale ≤ tol*Tail.cut/2) (by gcongr;exact tp.le;exact hw.start)
  have hu : point a h i l - ((k:ℝ)/scale + (w:ℝ)/scale/m*(i+Fine.node l)) =
      h*(gauss32Node l-Fine.node l) + (h-(w:ℝ)/scale/m)*(i+Fine.node l) := by
    rw [hw.base,point_eq]; ring
  have he : |h*(gauss32Node l-Fine.node l)| ≤ 1/scale := by
    rw [abs_mul,abs_of_pos hw.step]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw.short).trans (Fine.node_error l)
  rw [Close,abs_sub_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht.1 tp.le)
  refine (abs_sub_le _ ((k:ℝ)/scale + (w:ℝ)/scale/m*(i+Fine.node l)) _).trans ?_
  rw [hu]
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add he (width_error hw hi l)))
    (rounding k w hi l)).trans (by
      rw [show (2:ℝ)/scale = 1/scale+1/scale by ring] at hb
      linarith only [hb])

theorem place_ok (hw : Grid a h m k w) (hi : i < m) (l : Fin 32) :
    let t := point a h i l
    let idx := place k w m i l
    t ∈ Icc Tail.cut Real.pi ∧ Close t idx ∧
      |initialNewtonProfile t - height Density.a2 idx| ≤ 1/2^192 ∧
      |Solo.F t - height Density.a3 idx| ≤ 1/2^192 := by
  have ht := point_range hw hi l
  have hn := place_close hw hi l
  have hh := hw.start.trans ht.1
  exact ⟨⟨hh,ht.2⟩,hn,heights ⟨Bridge.pc.trans_le hh,ht.2⟩ hn⟩

end
end VortexM2.GlobalQ
