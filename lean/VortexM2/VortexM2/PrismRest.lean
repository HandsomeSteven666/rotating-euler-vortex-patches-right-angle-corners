import VortexM2.PrismTip

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Sector Exchange
variable {I : Bracket} {q : ℝ → ℝ} {J : ℝ → Bracket} {M A : ℝ}

/-- The first angular interval is handled analytically. Each later strip
can use either expression for the inner integrand. -/
def Rest (m : ℕ) (F q P : ℝ → ℝ) (I : Bracket) (δ : ℝ) : Prop :=
  Partition (fun a b => StableStrip m F q P I a b ∨ StripBound m F P I a b) δ Real.pi

theorem Rest.tail (h : Rest m F q P I δ) (hm : 2 ≤ m) (hf : Ridge.Data F)
    (hq : ∀ s ∈ Ioc (0:ℝ) Real.pi, s*q s = F s)
    (hp : ∀ t ∈ Ioc (0:ℝ) Real.pi, |P t| ≤ 12615)
    (hc : Rate P u v) (hb : penalty u v (cut m) (corner m)+fee*Real.pi ≤ allowance)
    (hs : s ∈ Ioc 0 Real.pi) (hd : δ < s) :
    Margin.mixed m F P s ∈ Icc ((spread I).lo s) ((spread I).hi s) := by
  obtain ⟨a,b,hx,he⟩ := Partition.locate h (show s ∈ Ioc δ Real.pi from ⟨hd,hs.2⟩)
  change (I.lo s-allowance ≤ _) ∧ (_ ≤ I.hi s+allowance)
  rcases he with ⟨l,j,ht,hj⟩|⟨l,j,ht,hj⟩
  · have hv : Table (fun t l k => Exchange.kernel m F P (cut m) (corner m) s t ∈ Icc l k)
        0 Real.pi (l-fee*(Real.pi-0)) (j+fee*(Real.pi-0)) := by
      apply ht.inflate fee
      intro t hy y z hh
      have hg := abs_le.mp (stable_gap m hf hs (hq s hs) (hp t hy))
      have hz := hh s hx
      constructor <;> linarith only [hg.1,hg.2,hz.1,hz.2]
    have hg := hc.estimate hm hf hs (cut_mem m) (corner_mem m) hv
    constructor <;> linarith only [(hj s hx).1,(hj s hx).2,hg.1,hg.2,hb]
  have hv : Table (fun t l k => Exchange.kernel m F P (cut m) (corner m) s t ∈ Icc l k)
      0 Real.pi l j := ht.weaken fun _ _ _ hh => by rw [kernel_pair];exact hh s hx
  have hg := hc.estimate hm hf hs (cut_mem m) (corner_mem m) hv
  have hx' := mul_nonneg fee_pos Real.pi_pos.le
  constructor <;> linarith only [(hj s hx).1,(hj s hx).2,hg.1,hg.2,hb,hx']

def start2 : ℝ := 1/32768
def start3 : ℝ := 1/1536

def Columns2 (I : Dozen.Id → Bracket) :=
  ∀ i, Rest 2 Scalar.old shape2 (Dozen.ratio i) (I i) start2
def Columns3 (I : Bracket) := Rest 3 Solo.F shape3 Solo.ratio I start3

theorem Columns2.tail {I : Dozen.Id → Bracket} (h : Columns2 I) (i : Dozen.Id)
    (hs : s ∈ Ioc 0 Real.pi) (hd : start2 < s) :
    Dozen.q i s ∈ Icc ((spread (I i)).lo s) ((spread (I i)).hi s) :=
  (h i).tail le_rfl Ridge.data2 (fun _ hx => shape_two hx) (fun _ ht => (ratio_cap i ht).1)
    (rate_two i) budget_guard.1 hs hd

theorem Columns3.tail (h : Columns3 I) (hs : s ∈ Ioc 0 Real.pi) (hd : start3 < s) :
    Solo.q s ∈ Icc ((spread I).lo s) ((spread I).hi s) :=
  Rest.tail h (by decide) Ridge.data3 (fun _ hx => shape_three hx) (fun _ ht => solo_cap ht)
    rate_three budget_guard.2 hs hd

end
end VortexM2.Prism
