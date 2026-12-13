import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 13:9:1-2. The hearing wife’s union releases her co-wife. The converse disables without releasing.
MODEL: Compare the state of the other wife under the two possible first unions. An unresolved disability still requires disposition.
-/
namespace Talmud.UnequalRelease
open Catalog

def record (hearingFirst freed disabled : Prop) := (hearingFirst ∧ freed ∧ ¬disabled) ∨ (¬hearingFirst ∧ ¬freed ∧ disabled)

theorem criterion (h f d : Prop) (a : record h f d) :
    (¬f ↔ d) ∧ ¬(f ∧ d) := by
  simp [record] at * <;> grind

theorem boundary (h f d x y : Prop) (a : record h f d) (b : record x f y) :
    (h ↔ x) ∧ (d ↔ y) := by
  simp [record] at * <;> grind

end Talmud.UnequalRelease
