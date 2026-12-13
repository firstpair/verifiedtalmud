import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 5:2:6. Rabbi Akiva and the Sages reverse results for new growth in the two histories ending with a roof.
MODEL: Compare the two cases only, distinguishing the initially open case from removal and replacement of the roof.
-/
namespace Talmud.RoofHistoryGrowth
open Catalog

def test (v : Person) (o a : Prop) := v=«rabbi-akiva» ∧ ((o ∧ a) ∨ (¬o ∧ ¬a))

theorem criterion (o a : Prop) :
    test «rabbi-akiva» o a ↔ ¬test «rabbi-akiva» (¬o) a := by
  simp [test] at * <;> grind

theorem boundary (o a : Prop) :
    test «rabbi-akiva» o a ↔ test «rabbi-akiva» (¬o) (¬a) := by
  simp [test] at * <;> grind

end Talmud.RoofHistoryGrowth
