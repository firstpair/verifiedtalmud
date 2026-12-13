import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 2:2:9. Rabbi Yaakov bar Idi is one of the paired reporters differing on marital status.
MODEL: Take the suggested timing explanation as reconciling the descriptions by a change from married at the outset to single later. Do not assign a position to either reporter. Restrict to an interval with at most one change away from marriage.
-/
namespace Talmud.ConflictingStatusReports
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-yaakov-b-idi» ∧ ((b → a))

theorem criterion (a b : Prop) :
    (test «rabbi-yaakov-b-idi» a b ∧ ¬(a ↔ b)) ↔ a ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) (h : test «rabbi-yaakov-b-idi» a b) (q : test «rabbi-yaakov-b-idi» b c) :
    test «rabbi-yaakov-b-idi» a c ∧ (¬(a ↔ c) ↔ ¬(a ↔ b) ∨ ¬(b ↔ c)) := by
  simp [test] at * <;> grind

end Talmud.ConflictingStatusReports
