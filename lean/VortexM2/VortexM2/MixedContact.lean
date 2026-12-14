import VortexM2.HeightQuotient
import VortexM2.RibbonPrefix
import VortexM2.ContactMesh

/-! For each mixed test the only non-elementary quantities left to enclose
are two integrals over fixed wall subgraphs and their negative ribbons. -/
open Set MeasureTheory
namespace VortexM2.Cell
open Band Sector Source Wall
noncomputable section

def bot (m : ℕ) := L (config m)
def top (m : ℕ) := U (config m)
def band (m : ℕ) := strip (bot m) (top m)
def rate (m : ℕ) := 2/(m:ℝ)
def beta (m : ℕ) (t z : ℝ) := t*Qb (rate m) z
def joint (m : ℕ) (d t z : ℝ) := after (eps d) (test m d t (beta m t z))
def raw (m : ℕ) (upper : Bool) (d t z : ℝ) :=
  let f := joint m d t z
  (if upper then -block (8/5) (top m) f else block (8/5) (bot m) f) -
    ribbon (8/5) (bot m) (top m) f
def need (d : ℝ) (r : ℕ) := pad d + 4*Real.pi*d^2*((r:ℝ)/10^9)
def Mixed (m : ℕ) (a c : ℝ) (l h : ℕ) : Prop :=
  need a l ≤ raw m false a (bot m c) (bot m a) ∧
  need c h ≤ raw m true c (top m a) (top m c)

variable {m : ℕ} {G : ℝ → ℝ} {a c d t z : ℝ} {l h : ℕ}

theorem walls (m : ℕ) : Cone (bot m) (top m) (8/5) (7/5) := cone (bounds m)
theorem rate_pos (hm : 1 ≤ m) : 0 < rate m := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  unfold rate
  positivity

theorem beta_range (hm : 1 ≤ m) (ht : 0 ≤ t) (hz : 0 < z) :
    beta m t z ∈ Icc 0 t := by
  have hq := Qb_antitoneOn_Ici (rate_pos hm) (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
    (show z ∈ Ici 0 from hz.le) hz.le
  rw [show Qb (rate m) 0 = 1 by simp [Qb]] at hq
  exact ⟨mul_nonneg ht (Qb_pos (rate_pos hm) hz).le,mul_le_of_le_one_right ht hq⟩

theorem beta_same (m : ℕ) (ht : 0 < t) : beta m t t = height m t := by
  rw [beta,Qb_of_pos ht,rate,height,weight,neg_mul,← mul_div_assoc,mul_comm t]
  rw [← div_div_eq_mul_div]
  field_simp
  ring

theorem bound (hm : 1 ≤ m) (hg : G ∈ band m)
    (hd : d ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 (8/5)) (htd : t ≤ 2*d) (hz : 0 < z) :
    raw m false d t z - pad d ≤ 4*Real.pi*(potential m G d t - beta m t z*flux m G) ∧
    raw m true d t z - pad d ≤ -(4*Real.pi*(potential m G d t - beta m t z*flux m G)) := by
  have hc := (walls m).cap hg
  have he := truncate m hg.2.measurable hc hd ⟨ht.1.le,ht.2⟩ htd
    (beta_range hm ht.1.le hz) (show eps d ∈ Icc 0 (eps d) from
      ⟨by unfold eps; have := hd.1; positivity,le_rfl⟩)
  have hi : Integrable (joint m d t z) (rect (8/5)) :=
    after_int _ (test_int _ _ _ _ ⟨hd.1.le,hd.2⟩)
  have h := compare hi hg.1.1 hg.1.2
  rw [real_test m hg.2.measurable hc ⟨hd.1.le,hd.2⟩,← mul_assoc,
    mul_one_div_cancel (by positivity : 4*Real.pi ≠ 0),one_mul]
  change |block _ G _ - block _ G (joint m d t z)| ≤ pad d at he
  simp only [raw,Bool.false_eq_true,if_false,if_true]
  constructor <;> linarith only [h.1,h.2,(abs_le.mp he).1,(abs_le.mp he).2]

theorem inc (hg : G ∈ band m) (ha : 0 < a) (hc : c ≤ Real.pi) (t : ℝ) (ht : 0 < t) :
    MonotoneOn (fun s => potential m G s t / t) (Icc a c) := by
  intro x hx y hy h
  have hh := (angle m (walls m) hg ht.le).2
    ⟨ha.le.trans hx.1,hx.2.trans hc⟩ ⟨ha.le.trans hy.1,hy.2.trans hc⟩ h
  simp only [H] at hh
  exact div_le_div_of_nonneg_right (by linarith) ht.le

theorem payoff (hd : 0 < d) (hr : 0 < l) : pad d < need d l := by
  unfold need
  exact lt_add_of_pos_right _ (by positivity)

def Signs (m : ℕ) (d : ℝ) :=
  ∀ G ∈ band m, 0 < H m G d (bot m d) ∧ H m G d (top m d) < 0

theorem mixed (hm : 1 ≤ m) (ha : 0 < a) (hc : c ≤ Real.pi) (hr : 7*c ≤ 10*a)
    (hl : 0 < l) (hh : 0 < h) (e : Mixed m a c l h) (hd : d ∈ Icc a c) : Signs m d := by
  intro G hg
  have hsub (x : ℝ) (hx : x ∈ Icc a c) : x ∈ Ioc 0 Real.pi :=
    ⟨ha.trans_le hx.1,hx.2.trans hc⟩
  have w := walls m
  have h0 : bot m ∈ band m := ⟨⟨le_rfl,w.order⟩,w.Lmono⟩
  have h1 : top m ∈ band m := ⟨⟨w.order,le_rfl⟩,w.Umono⟩
  have hac := hd.1.trans hd.2
  have ha' := hsub a ⟨le_rfl,hac⟩
  have hc' := hsub c ⟨hac,le_rfl⟩
  have hd' := hsub d hd
  have hp (x : ℝ) (hx : x ∈ Icc a c) := (interior_height w h0 (hsub x hx)).1
  have hq (x : ℝ) (hx : x ∈ Icc a c) := (interior_height w h1 (hsub x hx)).1
  have hf := (flux_bounds hm hg.2.measurable
    (fun _ hx hy => (interior_height w hg ⟨hx,hy⟩).1)
    (M := 8/5) (fun x hx => (w.cap hg x hx).2.1)).1.le
  have dec (x : ℝ) (hx : x ∈ Icc a c) :=
    Reflected.quotient m hg.2 (w.cap hg) (d := x) ⟨(hsub x hx).1.le,(hsub x hx).2⟩
  constructor
  · have ht := interior_height w h0 hc'
    have hb := (bound hm hg ha' ht (by linarith [(w.cap h0 c hc').2.2])
      (hp a ⟨le_rfl,hac⟩)).1
    have hx : 0 < potential m G a (bot m c) - beta m (bot m c) (bot m a)*flux m G :=
      pos_of_mul_pos_right (by linarith only [hb,e.1,payoff ha hl]) (by positivity : 0 ≤ 4*Real.pi)
    have hy := mixed_endpoint_lower_contact (rate_pos hm) hd.1 hd.2 (w.Lmono.monotoneOn _)
      hp hf (inc hg ha hc) dec hx
    rw [H,← beta_same m (hp _ hd),mul_comm (beta _ _ _)]
    exact hy
  have ht := interior_height w h1 ha'
  have hb := (bound hm hg hc' ht (by linarith [(w.cap h1 a ha').2.2])
    (hq c ⟨hac,le_rfl⟩)).2
  have hx : potential m G c (top m a) - beta m (top m a) (top m c)*flux m G < 0 := by
    apply lt_of_not_ge
    intro hnon
    have hpos := mul_nonneg (by positivity : 0 ≤ 4*Real.pi) hnon
    linarith only [hb,hpos,e.2,payoff hc'.1 hh]
  have hy := mixed_endpoint_upper_contact (rate_pos hm) hd.1 hd.2 (w.Umono.monotoneOn _)
    hq hf (inc hg ha hc) dec hx
  rw [H,← beta_same m (hq _ hd),mul_comm (beta _ _ _)]
  exact hy

#print axioms mixed
end
end VortexM2.Cell
