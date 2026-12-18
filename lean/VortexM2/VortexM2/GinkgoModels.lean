import VortexM2.GinkgoRecover
import VortexM2.GinkgoTiles
import VortexM2.GinkgoCheck200
import VortexM2.GinkgoCheck201
import VortexM2.GinkgoCheck210
import VortexM2.GinkgoCheck211
import VortexM2.GinkgoCheck220
import VortexM2.GinkgoCheck221
import VortexM2.GinkgoCheck230
import VortexM2.GinkgoCheck231
import VortexM2.GinkgoCheck240
import VortexM2.GinkgoCheck241
import VortexM2.GinkgoCheck250
import VortexM2.GinkgoCheck251
import VortexM2.GinkgoCheck260
import VortexM2.GinkgoCheck261
import VortexM2.GinkgoCheck270
import VortexM2.GinkgoCheck271
import VortexM2.GinkgoCheck300
import VortexM2.GinkgoCheck301
import VortexM2.GinkgoCheck310
import VortexM2.GinkgoCheck311
import VortexM2.GinkgoCheck320
import VortexM2.GinkgoCheck321
import VortexM2.GinkgoCheck330
import VortexM2.GinkgoCheck331
import VortexM2.GinkgoCheck340
import VortexM2.GinkgoCheck341
import VortexM2.GinkgoCheck350
import VortexM2.GinkgoCheck351
import VortexM2.GinkgoCheck360
import VortexM2.GinkgoCheck361
import VortexM2.GinkgoCheck370
import VortexM2.GinkgoCheck371

open Set hiding prod
namespace VortexM2.Ginkgo
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load Exact shape sheet select)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y t a₀ b₀ h l ε δ : ℝ} {v₀ : Grid} {Z W X Y : ℂ}

theorem pass200 : Good 2 0 false tile200 :=
  Or.inr ⟨size200,aux200, Or.inr ⟨rfl, fast200⟩⟩

theorem pass201 : Good 2 0 true tile201 :=
  Or.inr ⟨size201,aux201, Or.inl fast201⟩

theorem pass210 : Good 2 1 false tile210 :=
  Or.inr ⟨size210,aux210, Or.inl fast210⟩

theorem pass211 : Good 2 1 true tile211 :=
  Or.inr ⟨size211,aux211, Or.inl fast211⟩

theorem pass220 : Good 2 2 false tile220 :=
  Or.inr ⟨size220,aux220, Or.inl fast220⟩

theorem pass221 : Good 2 2 true tile221 :=
  Or.inr ⟨size221,aux221, Or.inl fast221⟩

theorem pass230 : Good 2 3 false tile230 :=
  Or.inr ⟨size230,aux230, Or.inl fast230⟩

theorem pass231 : Good 2 3 true tile231 :=
  Or.inl ⟨size231,Bool.and_eq_true_iff.mpr ⟨a231r,a231i⟩,
    Bool.and_eq_true_iff.mpr ⟨b231r,b231i⟩⟩

theorem pass240 : Good 2 4 false tile240 :=
  Or.inr ⟨size240,aux240, Or.inl fast240⟩

theorem pass241 : Good 2 4 true tile241 :=
  Or.inl ⟨size241,Bool.and_eq_true_iff.mpr ⟨a241r,a241i⟩,
    Bool.and_eq_true_iff.mpr ⟨b241r,b241i⟩⟩

theorem pass250 : Good 2 5 false tile250 :=
  Or.inl ⟨size250,Bool.and_eq_true_iff.mpr ⟨a250r,a250i⟩,
    Bool.and_eq_true_iff.mpr ⟨b250r,b250i⟩⟩

theorem pass251 : Good 2 5 true tile251 :=
  Or.inl ⟨size251,Bool.and_eq_true_iff.mpr ⟨a251r,a251i⟩,
    Bool.and_eq_true_iff.mpr ⟨b251r,b251i⟩⟩

theorem pass260 : Good 2 6 false tile260 :=
  Or.inl ⟨size260,Bool.and_eq_true_iff.mpr ⟨a260r,a260i⟩,
    Bool.and_eq_true_iff.mpr ⟨b260r,b260i⟩⟩

theorem pass261 : Good 2 6 true tile261 :=
  Or.inl ⟨size261,Bool.and_eq_true_iff.mpr ⟨a261r,a261i⟩,
    Bool.and_eq_true_iff.mpr ⟨b261r,b261i⟩⟩

theorem pass270 : Good 2 7 false tile270 :=
  Or.inr ⟨size270,aux270, Or.inl fast270⟩

theorem pass271 : Good 2 7 true tile271 :=
  Or.inr ⟨size271,aux271, Or.inl fast271⟩

theorem pass300 : Good 3 0 false tile300 :=
  Or.inr ⟨size300,aux300, Or.inr ⟨rfl, fast300⟩⟩

theorem pass301 : Good 3 0 true tile301 :=
  Or.inr ⟨size301,aux301, Or.inr ⟨rfl, fast301⟩⟩

theorem pass310 : Good 3 1 false tile310 :=
  Or.inr ⟨size310,aux310, Or.inl fast310⟩

theorem pass311 : Good 3 1 true tile311 :=
  Or.inr ⟨size311,aux311, Or.inl fast311⟩

theorem pass320 : Good 3 2 false tile320 :=
  Or.inr ⟨size320,aux320, Or.inl fast320⟩

theorem pass321 : Good 3 2 true tile321 :=
  Or.inr ⟨size321,aux321, Or.inl fast321⟩

theorem pass330 : Good 3 3 false tile330 :=
  Or.inr ⟨size330,aux330, Or.inl fast330⟩

theorem pass331 : Good 3 3 true tile331 :=
  Or.inl ⟨size331,Bool.and_eq_true_iff.mpr ⟨a331r,a331i⟩,
    Bool.and_eq_true_iff.mpr ⟨b331r,b331i⟩⟩

theorem pass340 : Good 3 4 false tile340 :=
  Or.inr ⟨size340,aux340, Or.inl fast340⟩

theorem pass341 : Good 3 4 true tile341 :=
  Or.inl ⟨size341,Bool.and_eq_true_iff.mpr ⟨a341r,a341i⟩,
    Bool.and_eq_true_iff.mpr ⟨b341r,b341i⟩⟩

theorem pass350 : Good 3 5 false tile350 :=
  Or.inr ⟨size350,aux350, Or.inl fast350⟩

theorem pass351 : Good 3 5 true tile351 :=
  Or.inl ⟨size351,Bool.and_eq_true_iff.mpr ⟨a351r,a351i⟩,
    Bool.and_eq_true_iff.mpr ⟨b351r,b351i⟩⟩

theorem pass360 : Good 3 6 false tile360 :=
  Or.inr ⟨size360,aux360, Or.inl fast360⟩

theorem pass361 : Good 3 6 true tile361 :=
  Or.inl ⟨size361,Bool.and_eq_true_iff.mpr ⟨a361r,a361i⟩,
    Bool.and_eq_true_iff.mpr ⟨b361r,b361i⟩⟩

theorem pass370 : Good 3 7 false tile370 :=
  Or.inr ⟨size370,aux370, Or.inl fast370⟩

theorem pass371 : Good 3 7 true tile371 :=
  Or.inr ⟨size371,aux371, Or.inl fast371⟩

theorem passed (hm : m ∈ Icc 2 3) (hj : j < 8) (p : Bool) : Good m j p (data m j p) := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> interval_cases j <;> cases p
  · exact pass200
  · exact pass201
  · exact pass210
  · exact pass211
  · exact pass220
  · exact pass221
  · exact pass230
  · exact pass231
  · exact pass240
  · exact pass241
  · exact pass250
  · exact pass251
  · exact pass260
  · exact pass261
  · exact pass270
  · exact pass271
  · exact pass300
  · exact pass301
  · exact pass310
  · exact pass311
  · exact pass320
  · exact pass321
  · exact pass330
  · exact pass331
  · exact pass340
  · exact pass341
  · exact pass350
  · exact pass351
  · exact pass360
  · exact pass361
  · exact pass370
  exact pass371

end
end VortexM2.Ginkgo
