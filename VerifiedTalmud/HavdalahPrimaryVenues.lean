import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 5:2:9. The passage infers priority of the cup from Rabbi Yohanan and dual priority from Shmuel.
MODEL: Compare coverage of primary venues only. Secondary practice may remain due even when primary coverage is complete.
-/
namespace Talmud.HavdalahPrimaryVenues
open Catalog

def test (v : Person) (c p : Prop) := c ∧ (v=«rabbi-yochanan-b-napacha» ∨ v=«shmuel-(amora)» ∧ p)

theorem criterion (c p : Prop) :
    test «rabbi-yochanan-b-napacha» c p ∧ ¬test «shmuel-(amora)» c p ↔ c ∧ ¬p := by
  simp [test,«rabbi-yochanan-b-napacha»,«shmuel-(amora)»] at * <;> grind

theorem boundary (c p : Prop) :
    ¬test «rabbi-yochanan-b-napacha» c p ∧ test «shmuel-(amora)» True p ↔ ¬c ∧ p := by
  simp [test,«rabbi-yochanan-b-napacha»,«shmuel-(amora)»] at * <;> grind

end Talmud.HavdalahPrimaryVenues
