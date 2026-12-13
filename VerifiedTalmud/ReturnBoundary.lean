import VerifiedTalmud.Catalog
/-! 10:1:4–5. INFERENCE Compare the time of consumption with the time of receipt. Only the first direction is explicitly introduced in Rabbi Avina’s name. -/
namespace Talmud.ReturnBoundary
open Catalog

def recoup (p : Person) (back used : Nat) := p = «rabbi-avina» ∧ back ≤ used
def returnable (back received : Nat) := back ≤ received

theorem symmetry (back t : Nat) : recoup «rabbi-avina» back t ↔ returnable back t := by
  simp [recoup,returnable]

theorem divergence (back x y : Nat) :
    (recoup «rabbi-avina» back x ∧ ¬ returnable back y) ↔ y < back ∧ back ≤ x := by
  rw [symmetry]
  unfold returnable
  omega

theorem interval (back x y : Nat) (h : x ≤ y) (a : recoup «rabbi-avina» back x) :
    returnable back y := Nat.le_trans a.2 h

end Talmud.ReturnBoundary
