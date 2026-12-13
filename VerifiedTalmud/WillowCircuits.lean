import VerifiedTalmud.Catalog
/-! 45a:2. Model the two opening formulas separately from the schedule for the seven-day observance. Count completed circuits, using one-based day numbers. -/
namespace Talmud.WillowCircuits
open Catalog

def circuits (day : Nat) := if day = 7 then 7 else 1
def invocation (teacher : Person) (day count : Nat) :=
  teacher = «rabbi-yehudah-b-ilai» ∧ 1 ≤ day ∧ day ≤ 7 ∧ count = circuits day

theorem finalDay {d n : Nat} (h : invocation «rabbi-yehudah-b-ilai» d n) : 1 < n ↔ d = 7 := by
  rcases h with ⟨_,_,_,rfl⟩
  unfold circuits
  split <;> omega

theorem week (f : Nat → Nat) (h : ∀ d, 1 ≤ d → d ≤ 7 → invocation «rabbi-yehudah-b-ilai» d (f d)) :
    f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 = 13 := by
  have e (d : Nat) (a : 1 ≤ d) (b : d ≤ 7) := (h d a b).2.2.2
  rw [e 1 (by decide) (by decide)]
  rw [e 2 (by decide) (by decide)]
  rw [e 3 (by decide) (by decide)]
  rw [e 4 (by decide) (by decide)]
  rw [e 5 (by decide) (by decide)]
  rw [e 6 (by decide) (by decide)]
  rw [e 7 (by decide) (by decide)]
  decide

end Talmud.WillowCircuits
