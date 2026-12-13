import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 20a:9-12. Ulla gives the vegetable rationale and the final distinction uses a festival adjacent to the Sabbath.
MODEL: For the final comparison treat the vegetable concern as active for Ulla and remediable under the rival account. Allow the funeral concern under both if others cannot attend. Assume adjacency and other calendar conditions fixed.
-/
namespace Talmud.FestivalSeparationReasons
open Catalog

def test (who : Person) (v d a : Prop) := who=«ulla» ∧ (v ∨ d ∧ ¬a)

theorem criterion (v d a : Prop) :
    (test «ulla» v d a ∧ ¬(d ∧ ¬a)) ↔ v ∧ (¬d ∨ a) := by
  simp [test] at * <;> grind

theorem boundary (v d a : Prop) (h : test «ulla» v d a) (q : ¬v) :
    d ∧ ¬a ∧ ¬test «ulla» v d True := by
  simp [test] at * <;> grind

end Talmud.FestivalSeparationReasons
