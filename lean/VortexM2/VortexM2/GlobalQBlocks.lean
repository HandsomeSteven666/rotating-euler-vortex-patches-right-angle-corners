import VortexM2.GlobalQPlace

open Set MeasureTheory Filter
namespace VortexM2.GlobalQ
noncomputable section
open Wall (Poly val)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Fine (scale scale_pos)
variable {k n j : ℕ} {A L : Poly} {c : List ℕ}

variable {h : ℝ} {w : ℕ}

theorem from_block (hb : Moments.Block a h b m)
    (hk : (k:ℝ)/scale = a) (hw : |(m:ℝ)*h - (w:ℝ)/scale| ≤ tol*a/2) :
    Grid a h m k w :=
  ⟨hb.start,hb.eq.trans_le hb.stop,hb.step,hb.short.trans (by norm_num),hk,hw⟩

theorem doubled (hb : Moments.Block a (a/m) (a*2) m) (hk : (k:ℝ)/scale = a) :
    Grid a (a/m) m k k := by
  apply from_block hb hk
  have hp := Bridge.pc.trans_le hb.start
  rw [hk,show (m:ℝ)*(a/m) = a by linarith only [hb.eq],sub_self,abs_zero]
  exact (div_pos (mul_pos tp hp) two_pos).le

def smallSeed (j : ℕ) := 2^320 * 2^j
def wideSeed (j : ℕ) := 2^381 * 2^j
def endWidth := pic - 2*scale

theorem small (hj : j < 61) :
    Grid (Window.node Tail.cut j) (Window.node Tail.cut j/10) 10
      (smallSeed j) (smallSeed j) := by
  have hl := Window.node_mono Bridge.pc
  have hu := hl (show j+1 ≤ 61 from hj)
  rw [Window.step] at hu
  have hb := Moments.small_block ((Window.node_zero _).symm.trans_le (hl (Nat.zero_le j)))
    (hu.trans (by norm_num [Window.node,Tail.cut]))
  have hh : (smallSeed j:ℝ)/scale = Window.node Tail.cut j := by
    norm_num [Window.node,smallSeed,Tail.cut,scale]
    ring
  have hc : Moments.Block (Window.node Tail.cut j)
      (Window.node Tail.cut j / ((10:ℕ):ℝ)) (Window.node Tail.cut j*2) 10 := by simpa using hb
  simpa using doubled hc hh

theorem wide (hj : j < 4) :
    Grid (Window.node (1/8) j) (Window.node (1/8) j/80) 80
      (wideSeed j) (wideSeed j) := by
  have hl := Window.node_mono (show (0:ℝ) < 1/8 by norm_num)
  have hu := hl (show j+1 ≤ 4 from hj)
  rw [Window.step] at hu
  have hb := Moments.wide_block ((Window.node_zero _).symm.trans_le (hl (Nat.zero_le j)))
    (hu.trans (by norm_num [Window.node]))
  have hh : (wideSeed j:ℝ)/scale = Window.node (1/8) j := by
    norm_num [Window.node,wideSeed,scale]
    ring
  have hc : Moments.Block (Window.node (1/8) j)
      (Window.node (1/8) j / ((80:ℕ):ℝ)) (Window.node (1/8) j*2) 80 := by simpa using hb
  simpa using doubled hc hh

theorem last : Grid 2 ((Real.pi-2)/50) 50 (2*scale) endWidth := by
  have hs := scale_pos
  have he : 2*scale ≤ pic := by exact_mod_cast (le_div_iff₀ hs).mp pi_low
  refine from_block Moments.end_block ?_ ?_
  · rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ hs.ne']
  · rw [endWidth,Nat.cast_sub he,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,sub_div (pic:ℝ),
      mul_div_cancel_right₀ _ hs.ne',show (50:ℝ)*((Real.pi-2)/50) = Real.pi-2 by ring,
      sub_sub_sub_cancel_right,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0),abs_sub_comm]
    exact pic_bound

end
end VortexM2.GlobalQ
