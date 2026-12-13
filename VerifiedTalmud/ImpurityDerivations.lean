import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 7b:8-9. Rabbi Yehuda reasons from the singled-out category. Rabbi Shimon reads the scope locally.
MODEL: Compare support for the same conclusion under loss of either proof premise, not competing practical rulings.
-/
namespace Talmud.ImpurityDerivations
open Catalog

def test (v : Person) (analogy localText : Prop) := (v=«rabbi-yehudah-b-ilai» ∧ analogy) ∨ (v=«shimon-bar-yochai» ∧ localText)

theorem independent (a l : Prop) :
    ¬(test «rabbi-yehudah-b-ilai» a l ↔ test «shimon-bar-yochai» a l) ↔ ¬(a ↔ l) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem resilience (a l : Prop) :
    ((test «rabbi-yehudah-b-ilai» a False ∨ test «shimon-bar-yochai» a False) ∧ (test «rabbi-yehudah-b-ilai» False l ∨ test «shimon-bar-yochai» False l)) ↔ a ∧ l := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.ImpurityDerivations
