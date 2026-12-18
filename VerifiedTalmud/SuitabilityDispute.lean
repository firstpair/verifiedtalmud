import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 53a:18-21. The Gemara proposes reading Rabbi Yehuda in agreement with Rabbi Akiva on ordinary prohibitions.
MODEL: Model only this challenged explanation concerning the additional marital category. A severe bar excludes betrothal on both readings. The rival reading allows it despite an ordinary prohibition. Assume other conditions present.
-/
namespace Talmud.SuitabilityDispute
open Catalog

def test (v w : Person) (s o : Prop) := v=«rabbi-yehudah-b-ilai» ∧ w=«rabbi-akiva» ∧ (¬s ∧ ¬o)

def attribution21 : List String := ["מתיב", "רב", "אושעיא", "איסור", "מצוה", "ואיסור", "קדושה", "חולצות", "ולא", "מתייבמות"]

def participant (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((attribution21.drop 1).take 2 = ["רב", "אושעיא"]) else
  false

theorem criterion (s o : Prop) :
    (participant «rav-hoshaya» = true) ∧
    ((¬s ∧ ¬test «rabbi-yehudah-b-ilai» «rabbi-akiva» s o) ↔ o ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-akiva»] at * <;> grind

theorem boundary (s o : Prop) (q : ¬test «rabbi-yehudah-b-ilai» «rabbi-akiva» s o) :
    (participant «rav-hoshaya» = true) ∧
    ((test «rabbi-yehudah-b-ilai» «rabbi-akiva» False o ↔ ¬o) ∧ (test «rabbi-yehudah-b-ilai» «rabbi-akiva» s False → o)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-akiva»] at * <;> grind

end Talmud.SuitabilityDispute
