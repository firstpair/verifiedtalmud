import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 1:3:5. Crispus reverses the direction of the reported tithe exchange. For money to produce both schools agree against fresh consecration.
MODEL: Compare directions only for a new exchange at the stated time. Exclude produce consecrated before destruction.
-/
namespace Talmud.ExchangeDirectionCorrection
open Catalog

def test (v : Person) (corrected toMoney strictSchool : Prop) := v=«rebbi-crispus» ∧ strictSchool ∧ (corrected ↔ toMoney)

theorem criterion (m s : Prop) :
    test «rebbi-crispus» True m s ∧ ¬test «rebbi-crispus» False m s ↔ m ∧ s := by
  simp [test] at * <;> grind

theorem boundary (m s : Prop) :
    (test «rebbi-crispus» True m s ↔ test «rebbi-crispus» False m s) ↔ ¬s := by
  simp [test] at * <;> grind

end Talmud.ExchangeDirectionCorrection
