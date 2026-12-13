import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 3:4:4. Rabbi Tarfon treats the remembrance as adverse while Rabbi Akiva argues from the additional phrase.
MODEL: Let g denote presence of the general phrase and m merit. Compare the adverse-only reading with the preceding merit-sensitive explanation when the added phrase is available. Keep the specific sin phrase fixed.
-/
namespace Talmud.RemembranceException
open Catalog

def test (v : Person) (g m : Prop) := (v=«rabbi-tarfon» ∨ v=«rabbi-akiva» ∧ ¬(g ∧ m))

theorem criterion (g m : Prop) :
    test «rabbi-tarfon» g m ∧ ¬test «rabbi-akiva» g m ↔ g ∧ m := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

theorem boundary (m : Prop) :
    (test «rabbi-tarfon» False m ↔ test «rabbi-akiva» False m) ∧ ((test «rabbi-akiva» False m ↔ test «rabbi-akiva» True m) ↔ ¬m) := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

end Talmud.RemembranceException
