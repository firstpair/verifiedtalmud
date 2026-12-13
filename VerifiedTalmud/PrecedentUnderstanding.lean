import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 2:4:11. Samuel’s reported warning against inference prompts competing distinctions by understanding and by controversy.
MODEL: Compare proposed grounds for blocking reliance in the exchange, without generalizing beyond its cases.
-/
namespace Talmud.PrecedentUnderstanding
open Catalog

def test (v : Person) (u d r : Prop) := v=«shmuel-(amora)» ∧ ((¬r ∧ ¬u) ∨ (r ∧ d))

theorem criterion (u d : Prop) :
    test «shmuel-(amora)» u d True ∧ ¬test «shmuel-(amora)» u d False ↔ d ∧ u := by
  simp [test] at * <;> grind

theorem boundary (u d : Prop) :
    (test «shmuel-(amora)» u d True ↔ test «shmuel-(amora)» u d False) ↔ (u ↔ ¬d) := by
  simp [test] at * <;> grind

end Talmud.PrecedentUnderstanding
