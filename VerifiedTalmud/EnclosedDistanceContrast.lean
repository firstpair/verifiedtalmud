import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 42b:8. Rabban Gamliel permits the entire enclosure while Rabbi Joshua limits movement to four cubits.
MODEL: Consider distances from entry within a straight enclosure. Compare only the named positions on being brought there, not the proposed analogy to carrying.
-/
namespace Talmud.EnclosedDistanceContrast
open Catalog

def test (v : Person) (l d : Nat) := d≤l ∧ (v=«rabban-gamliel» ∨ v=«rabbi-yehoshua-b-hananyah» ∧ d≤4)

theorem criterion (l d : Nat) :
    test «rabban-gamliel» l d ∧ ¬test «rabbi-yehoshua-b-hananyah» l d ↔ 4<d ∧ d≤l := by
  simp [test,«rabban-gamliel»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (l : Nat) :
    (test «rabban-gamliel» l l ↔ test «rabbi-yehoshua-b-hananyah» l l) ↔ l≤4 := by
  simp [test,«rabban-gamliel»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.EnclosedDistanceContrast
