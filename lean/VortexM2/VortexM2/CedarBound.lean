import VortexM2.CedarBlock

open Set hiding prod
namespace VortexM2.Cedar
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y : ℝ} {Z W X Y : ℂ}

variable {h g : Block} {f l : Surface}

theorem Exact.promote (hf : Exact k w h f) (ha : h.dx ≤ a) (hb : h.dy ≤ b) :
    Exact k w (h.promote k w a b) f := by
  intro hw
  change 2*a < w at hw
  have hu : a-h.dx < w := by omega
  have ht := (place_index hu (b-h.dy)).1.le
  have hd : 2*h.dx+(a-h.dx) < w := by omega
  obtain ⟨p,hp,hm,hs,hv⟩ := hf (by omega)
  refine ⟨delay ((a-h.dx)+w*(b-h.dy)) p,?_,?_,?_,fun x y Z W hz hr => ?_⟩
  · rw [Frond.pack_delay,hp];rfl
  · rw [Frond.mass_delay]
    exact hm
  · apply fits_delay
    exact (fits_shift hs ht hd).mono (by change _ ≤ 2*a;omega)
  · rw [eval_delay,eval_shift hs ht hd,hv x y Z W hz hr,point_place hu,Block.promote]
    rw [show Z^h.dx*W^h.dy*↑(f x y)*(Z^(a-h.dx)*W^(b-h.dy)) =
      (Z^h.dx*Z^(a-h.dx))*(W^h.dy*W^(b-h.dy))*↑(f x y) by ring,← pow_add,← pow_add,
      Nat.add_sub_of_le ha,Nat.add_sub_of_le hb]

theorem Exact.plus (hf : Exact k w h f) (hl : Exact k w g l) :
    Exact k w (Block.plus k w h g) (fun x y => f x y+l x y) := by
  intro hw
  obtain ⟨p,hp,hm,hs,hv⟩ := (hf.promote (le_max_left _ g.dx) (le_max_left _ g.dy)) hw
  obtain ⟨q,hq,hn,ht,hu⟩ := (hl.promote (le_max_right h.dx _) (le_max_right h.dy _)) hw
  refine ⟨add p q,?_,?_,fits_add hs ht,fun x y Z W hz hr => ?_⟩
  · rw [Mask.pack_add,hp,hq];rfl
  · exact (Density.mass_add _ _).trans (add_le_add hm hn)
  · rw [eval_add,hv x y Z W hz hr,hu x y Z W hz hr,Complex.ofReal_add,mul_add]
    rfl

theorem Exact.bound (hf : Exact k w h f) (ht : test k w n m h = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |f x y| ≤ (n:ℝ)*m := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq,Calyx.scan_eq] at ht
  obtain ⟨p,hp,hm,_,hv⟩ := hf ht.1
  obtain ⟨z,hz⟩ := Frond.circle hx
  obtain ⟨u,hu⟩ := Frond.circle hy
  have he := Cedar.bound 0 w p hz.norm hu.norm
  rw [hv x y z u hz hu,norm_mul,norm_mul,norm_pow,norm_pow,hz.norm,hu.norm,one_pow,one_pow,
    one_mul,one_mul,Complex.norm_real,Real.norm_eq_abs] at he
  have hh : 2*h.cost < (Mask.radix k:ℤ) ∧ Mask.accept k n m h.word = true := by
    simpa only [Frond.Block.test,Bool.and_eq_true,decide_eq_true_eq] using ht.2
  rw [← hp] at hh
  have hb := Mask.sound ((mul_le_mul_of_nonneg_left hm
    (by decide : (0:ℤ) ≤ 2)).trans_lt hh.1) hh.2
  exact he.trans (by exact_mod_cast hb)

end
end VortexM2.Cedar
