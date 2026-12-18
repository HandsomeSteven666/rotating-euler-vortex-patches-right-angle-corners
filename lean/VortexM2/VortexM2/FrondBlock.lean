import VortexM2.FrondAlgebra

open Filter
namespace VortexM2.Frond
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (prod mass mass_pos)
open Disk (value)
open Mask (pack radix)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

structure Circle (x : ℝ) (z : ℂ) : Prop where
  norm : ‖z‖ = 1
  coord : z+z⁻¹ = 2*x

theorem circle (hx : x ∈ Set.Icc (-1:ℝ) 1) : ∃ z, Circle x z := by
  let θ := Real.arccos x
  have hh : (polarUnit θ)⁻¹ = polarUnit (-θ) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← polarUnit_add,add_neg_cancel]
    apply Complex.ext <;> simp [polarUnit]
  refine ⟨polarUnit θ,polarUnit_norm _,?_⟩
  rw [hh]
  have he : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  apply Complex.ext <;> simp [polarUnit,he]
  ring

theorem Circle.ne (hc : Circle x z) : z ≠ 0 :=
  norm_pos_iff.mp (by rw [hc.norm];norm_num)

structure Block where
  offset : ℕ
  word : ℤ
  cost : ℤ

def Exact (k : ℕ) (b : Block) (f : ℝ → ℝ) : Prop :=
  ∃ p : Poly, pack k p = b.word ∧ mass p ≤ b.cost ∧
    ∀ x z, Circle x z → value p z = z^b.offset * (f x:ℂ)

def Block.scale (b : Block) (a : ℤ) : Block :=
  ⟨b.offset,a*b.word,(a.natAbs:ℤ)*b.cost⟩

def Block.times (b c : Block) : Block :=
  ⟨b.offset+c.offset,b.word*c.word,b.cost*c.cost⟩

def Block.plus (k : ℕ) (b c : Block) : Block :=
  let d := max b.offset c.offset
  ⟨d,bump k (d-b.offset)*b.word+bump k (d-c.offset)*c.word,b.cost+c.cost⟩

def Block.test (k n q : ℕ) (b : Block) :=
  decide (2*b.cost < radix k) && Mask.accept k n q b.word

variable {b₁ b₂ : Block} {q : ℕ}

theorem Exact.scale (hb : Exact k b₁ F) (a : ℤ) :
    Exact k (b₁.scale a) (fun x => a*F x) := by
  obtain ⟨p,hp,hm,hv⟩ := hb
  refine ⟨mul a p,?_,?_,fun x z hz => ?_⟩
  · rw [Mask.pack_mul,hp];rfl
  · rw [Density.mass_mul,Block.scale,Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  · rw [value_mul,hv x z hz,Block.scale]
    push_cast
    ring

theorem Exact.times (hb : Exact k b₁ F) (hc : Exact k b₂ G) :
    Exact k (b₁.times b₂) (fun x => F x*G x) := by
  obtain ⟨p,hp,hm,hv⟩ := hb
  obtain ⟨r,hr,hn,hw⟩ := hc
  refine ⟨prod p r,?_,?_,fun x z hz => ?_⟩
  · rw [Mask.pack_prod,hp,hr];rfl
  · exact (Density.mass_prod p r).trans (mul_le_mul hm hn (mass_pos r) ((mass_pos p).trans hm))
  · rw [value_prod,hv x z hz,hw x z hz,Block.times]
    simp only [pow_add,Complex.ofReal_mul]
    ring

theorem Exact.plus (hb : Exact k b₁ F) (hc : Exact k b₂ G) :
    Exact k (Block.plus k b₁ b₂) (fun x => F x+G x) := by
  obtain ⟨p,hp,hm,hv⟩ := hb
  obtain ⟨r,hr,hn,hw⟩ := hc
  let d := max b₁.offset b₂.offset
  refine ⟨add (delay (d-b₁.offset) p) (delay (d-b₂.offset) r),?_,?_,fun x z hz => ?_⟩
  · rw [Mask.pack_add,pack_delay,pack_delay,hp,hr];rfl
  · exact (Density.mass_add _ _).trans (by
      rw [mass_delay,mass_delay]
      exact add_le_add hm hn)
  · rw [value_add,value_delay,value_delay,hv x z hz,hw x z hz,← mul_assoc,← pow_add,
      Nat.sub_add_cancel (le_max_left _ _ : b₁.offset ≤ d),
      ← mul_assoc (z^(d-b₂.offset)),← pow_add,Nat.sub_add_cancel (le_max_right _ _ : b₂.offset ≤ d),
      ← mul_add,Complex.ofReal_add]
    rfl

theorem Exact.bound (hb : Exact k b₁ F) (ht : Block.test k n q b₁ = true)
    (hx : x ∈ Set.Icc (-1:ℝ) 1) : |F x| ≤ (n:ℝ)*q := by
  obtain ⟨p,hp,hm,hv⟩ := hb
  obtain ⟨z,hz⟩ := circle hx
  rw [Block.test,Bool.and_eq_true,decide_eq_true_eq,← hp] at ht
  have hh := Mask.sound ((mul_le_mul_of_nonneg_left hm (by decide : (0:ℤ) ≤ 2)).trans_lt ht.1) ht.2
  have he := value_bound p hz.norm
  rw [hv x z hz,norm_mul,norm_pow,hz.norm,one_pow,one_mul,Complex.norm_real,
    Real.norm_eq_abs] at he
  exact he.trans (by exact_mod_cast hh)

end
end VortexM2.Frond
