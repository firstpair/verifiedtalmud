import VerifiedTalmud.Catalog
/-! Megillah 16a:13–14,22. Distinguish the warning Haman receives
from Zeresh and his advisers from Harbonah’s change of side. Track the
latter by two phases, not by a single unchanging position. -/
namespace Talmud.HamanCounsel
open Catalog

def turn : List String := ["אף", "חרבונה", "רשע", "באותה", "עצה", "היה", "כיון", "שראה", "שלא", "נתקיימה", "עצתו", "מיד", "ברח"]

def warns (p q target : Person) := p = «zeresh» ∧ q = «haman» ∧ target = «mordekhai»
def joins (p q : Person) (failed : Bool) :=
  p = «charbonah» ∧ ((failed = false ∧ q = «haman») ∨ (failed = true ∧ q = «mordekhai»))
theorem before (p : Person) : joins «charbonah» p false ↔ p = «haman» := by simp [joins]
theorem afterFailure (p : Person) : joins «charbonah» p true ↔ p = «mordekhai» := by simp [joins]
theorem shift : ¬∃ p, joins «charbonah» p false ∧ joins «charbonah» p true := by
  simp [before,afterFailure, show «haman» ≠ «mordekhai» by decide]
theorem link (q t : Person) :
    warns «zeresh» q t ↔ joins «charbonah» q false ∧ joins «charbonah» t true := by
  simp [before,afterFailure,warns]

end Talmud.HamanCounsel
