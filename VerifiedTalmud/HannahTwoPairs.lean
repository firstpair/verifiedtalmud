import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 31b:17. Shmuel interprets Hannah’s request by two royal anointings whereas Rabbi Yohanan compares Samuel with Moses and Aaron together.
MODEL: Let s and d denote the two specific anointings and e equivalence to the specified prophetic pair. Treat the readings as logically independent criteria without asserting any historical absence.
-/
namespace Talmud.HannahTwoPairs
open Catalog

def test (v : Person) (s d e : Prop) := (v=«shmuel-(amora)» ∧ s ∧ d) ∨ (v=«rabbi-yochanan-b-napacha» ∧ e)

theorem criterion (s d e : Prop) :
    test «rabbi-yochanan-b-napacha» s d e ∧ ¬test «shmuel-(amora)» s d e ↔ e ∧ (¬s ∨ ¬d) := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d e : Prop) :
    (test «shmuel-(amora)» True d e ↔ test «rabbi-yochanan-b-napacha» True d e) ∧ ¬(test «shmuel-(amora)» False d e ↔ test «rabbi-yochanan-b-napacha» False d e) ↔ d ∧ e := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.HannahTwoPairs
