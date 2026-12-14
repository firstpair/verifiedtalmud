import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 10b:13-14. Both clauses are needed to exclude a compromise allowing proceeds but forbidding direct benefit.
MODEL: Test which permission profiles match each full position. Restrict both forms to the living animal.
-/
namespace Talmud.ValueBodyIndependence
open Catalog

def test (v : Person) (p b : Prop) := v=«shimon-bar-yochai» ∧ p ∧ b ∨ v=«rabbi-yehudah-b-ilai» ∧ ¬p ∧ ¬b

theorem criterion (p b : Prop) :
    ¬test «shimon-bar-yochai» p b ∧ ¬test «rabbi-yehudah-b-ilai» p b ↔ ¬(p ↔ b) := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (p b : Prop) :
    test «shimon-bar-yochai» p True ∧ test «rabbi-yehudah-b-ilai» False b ↔ p ∧ ¬b := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.ValueBodyIndependence
