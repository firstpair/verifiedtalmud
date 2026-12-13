import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 8:1:10. Rabbi Yoḥanan’s treatment of betrothal is extended by analogy to divorce. Shmuel takes divorce into account.
MODEL: Compare requiring notice of the act with a separate ground for concern. Distinguish taking notice from declaring validity.
-/
namespace Talmud.PartialStatusAnalogy
open Catalog

def test (v : Person) (divorce other : Prop) := v=«rabbi-yochanan-b-napacha» ∧ other ∨ v=«shmuel-(amora)» ∧ (divorce ∨ other)

theorem criterion (d o : Prop) :
    test «shmuel-(amora)» d o ∧ ¬test «rabbi-yochanan-b-napacha» d o ↔ d ∧ ¬o := by
  simp [test,«rabbi-yochanan-b-napacha»,«shmuel-(amora)»] at * <;> grind

theorem boundary (d o : Prop) :
    (test «rabbi-yochanan-b-napacha» d o ↔ test «shmuel-(amora)» d o) ↔ (d → o) := by
  simp [test,«rabbi-yochanan-b-napacha»,«shmuel-(amora)»] at * <;> grind

end Talmud.PartialStatusAnalogy
