import VortexM2.ExchangeGuard

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

variable {R T : ℝ → ℝ → ℝ → Prop}

theorem Table.inflate (h : Table R a b u v) (e : ℝ)
    (he : ∀ t ∈ Ioc a b, ∀ l k, R t l k → T t (l-e) (k+e)) :
    Table T a b (u-e*(b-a)) (v+e*(b-a)) := by
  induction h with
  | @leaf a b u v y z hab ht =>
    rw [show amount u v a b-e*(b-a) = amount (u-e) v a b by unfold amount;ring,
      show amount y z a b+e*(b-a) = amount (y+e) z a b by unfold amount;ring]
    apply Table.leaf hab
    intro t hx
    rw [show line (u-e) v t = line u v t-e by unfold line;ring,
      show line (y+e) z t = line y z t+e by unfold line;ring]
    exact he t hx _ _ (ht t hx)
  | @join a b x l k w j hx _ _ hl hr =>
    rw [show l+w-e*(b-a) = l-e*(x-a)+(w-e*(b-x)) by ring,
      show k+j+e*(b-a) = k+e*(x-a)+(j+e*(b-x)) by ring]
    exact Table.join hx (hl fun _ ht => he _ (Ioc_subset_Ioc le_rfl hx.2 ht))
      (hr fun _ ht => he _ (Ioc_subset_Ioc hx.1 le_rfl ht))

theorem solo_cap (ht : t ∈ Ioc (0:ℝ) Real.pi) : |Solo.ratio t| ≤ 12615 := by
  have he := coord_range ht
  have hp := pow_le_one₀ he.1 he.2 (n:=2)
  rw [solo_coord ht,short,abs_le]
  constructor <;> linarith only [he.1,he.2,hp,sq_nonneg (Dozen.coord t)]

end
end VortexM2.Exchange
