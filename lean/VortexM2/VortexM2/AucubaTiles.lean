import VortexM2.AucubaSizes2
import VortexM2.AucubaSizes3

open Set hiding prod
namespace VortexM2.Aucuba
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

open Linden (sized)
open Ginkgo (Tile)
def data2 : ℕ → Bool → Tile
  | 0, p => if p then tile201 else tile200
  | 1, p => if p then tile211 else tile210
  | 2, p => if p then tile221 else tile220
  | 3, p => if p then tile231 else tile230
  | 4, p => if p then tile241 else tile240
  | 5, p => if p then tile251 else tile250
  | 6, p => if p then tile261 else tile260
  | _, p => if p then tile271 else tile270

def data3 : ℕ → Bool → Tile
  | 0, p => if p then tile301 else tile300
  | 1, p => if p then tile311 else tile310
  | 2, p => if p then tile321 else tile320
  | 3, p => if p then tile331 else tile330
  | 4, p => if p then tile341 else tile340
  | 5, p => if p then tile351 else tile350
  | 6, p => if p then tile361 else tile360
  | _, p => if p then tile371 else tile370

def data (m j : ℕ) (p : Bool) := if m = 2 then data2 j p else data3 j p

theorem sizes_ok (hm : m ∈ Icc 2 3) (hj : j < 8) (p : Bool) : sized j (data m j p) = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> interval_cases j <;> cases p
  · exact size200
  · exact size201
  · exact size210
  · exact size211
  · exact size220
  · exact size221
  · exact size230
  · exact size231
  · exact size240
  · exact size241
  · exact size250
  · exact size251
  · exact size260
  · exact size261
  · exact size270
  · exact size271
  · exact size300
  · exact size301
  · exact size310
  · exact size311
  · exact size320
  · exact size321
  · exact size330
  · exact size331
  · exact size340
  · exact size341
  · exact size350
  · exact size351
  · exact size360
  · exact size361
  · exact size370
  exact size371

end
end VortexM2.Aucuba
