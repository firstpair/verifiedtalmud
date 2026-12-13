import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 5:3:9. Rabbi Akiva has one garden entrance closed and invokes the verse to answer a proposed student proxy.
MODEL: For the priest assume only the clean route is usable personally and a proxy can use either open route. Distinguish access from legal entitlement.
-/
namespace Talmud.GardenTitheAccess
open Catalog

def test (v : Person) (clean other proxy : Prop) := v=«rabbi-akiva» ∧ (clean ∨ ((clean ∨ other) ∧ proxy))

theorem criterion (c o : Prop) :
    test «rabbi-akiva» c o True ∧ ¬test «rabbi-akiva» c o False ↔ o ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (c p : Prop) :
    (∀ o : Prop, ¬test «rabbi-akiva» c o p) ↔ ¬c ∧ ¬p := by
  constructor
  · intro h
    simpa [test] using h True
  · intro h o
    simp [test] <;> grind

end Talmud.GardenTitheAccess
