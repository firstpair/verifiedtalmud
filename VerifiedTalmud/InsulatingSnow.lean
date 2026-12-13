import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 4:1:2. Rabbi Abba’s suspicion rationale contrasts with neglect of study in the case of snow or cold things.
MODEL: Compare two grounds for prohibition after dark, risk of unfinished preparation and interruption of study.
-/
namespace Talmud.InsulatingSnow
open Catalog

def test (v : Person) (r : Prop) := v=«rabbi-abba» ∧ (r)

theorem criterion (r s : Prop) :
    (test «rabbi-abba» r ↔ s) ↔ (r ∧ s ∨ ¬r ∧ ¬s) := by
  simp [test] at * <;> grind

theorem boundary (r s : Prop) :
    (¬test «rabbi-abba» r ∧ s) ↔ (s ∧ ¬r) := by
  simp [test] at * <;> grind

end Talmud.InsulatingSnow
