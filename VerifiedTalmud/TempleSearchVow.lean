import VerifiedTalmud.Catalog

namespace Talmud.TempleSearchVow
open Catalog

/- SOURCE: Zevachim 54b:8.
MODELING: Treat David's cited until clauses as timing constraints for the two activities. Satisfaction of the condition does not guarantee either activity. -/

def vow (p : Person) (found : Nat) (sleep : Nat) (entry : Nat) := p=«king-david» ∧ found≤sleep ∧ found≤entry

theorem earliestAction (found : Nat) (sleep : Nat) (entry : Nat) : vow «king-david» found sleep entry ↔ found≤min sleep entry := by
  unfold vow at *
  grind

theorem delayMargin (found : Nat) (sleep : Nat) (entry : Nat) : vow «king-david» found sleep entry → ∀ n : Nat, vow «king-david» (found+n) sleep entry ↔ n≤min (sleep-found) (entry-found) := by
  unfold vow at *
  grind

end Talmud.TempleSearchVow
