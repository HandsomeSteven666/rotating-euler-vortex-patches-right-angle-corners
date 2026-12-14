import VortexM2.ContactCells

/-! Only whole cells ending within the analytic interval can be omitted.
A cell crossing its right endpoint keeps the original proof obligation. -/
namespace VortexM2.Edge
open Contact

def Pending (m : ℕ) : Prop :=
  ∀ u k, Record (mesh m) u k → (mesh m).scale < 50000000 * right k → Cell.Row m u k

theorem from_full {m : ℕ} (e : Cell.Cells m) : Pending m :=
  fun u k h _ => e u k h

theorem after {m k : ℕ} {d : ℝ} (hd : 1/50000000 < d) (he : d ≤ last (mesh m) k) :
    (mesh m).scale < 50000000 * right k := by
  have hs : (0:ℝ) < (mesh m).scale := by exact_mod_cast (verified m).1
  have hh := (lt_div_iff₀ hs).mp (hd.trans_le (he.trans (min_le_right _ _)))
  have h : ((mesh m).scale : ℝ) < 50000000 * (right k : ℝ) := by linarith
  exact_mod_cast h

def pendingChunk (s : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, q =>
    (if s < 50000000 * right (q % radix s) then 1 else 0) +
      pendingChunk s n (q / radix s)

def countPending (v : Mesh) : ℕ :=
  (v.chunks.map fun p => pendingChunk v.scale p.count p.data).sum

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem rows5 : countPending (mesh 5) = 558 := by decide +kernel
theorem rows6 : countPending (mesh 6) = 2436 := by decide +kernel
theorem rows7 : countPending (mesh 7) = 1840 := by decide +kernel
theorem rows8 : countPending (mesh 8) = 1299 := by decide +kernel

theorem outstanding :
    countPending (mesh 5)+countPending (mesh 6)+countPending (mesh 7)+countPending (mesh 8) = 6133 := by
  rw [rows5,rows6,rows7,rows8]

#print axioms outstanding
end VortexM2.Edge
