import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 94b:13-14. Two surveys in the account of Hezekiah report no unlearned person in one area and no one ignorant of purity law in another.
MODEL: Track only the two negative search results, without extrapolation beyond those examined.
-/
namespace Talmud.HezekiahSurveyScope
open Catalog

def test (v : Person) (first second learned purity : Prop) := v=«hezekiah» ∧ (first → learned) ∧ (second → purity)

def attribution13 : List String := ["(ישעיהו", "י,", "כז)", "והיה", "ביום", "ההוא", "יסור", "סבלו", "מעל", "שכמך", "ועולו", "מעל", "צוארך", "וחובל", "עול", "מפני", "שמן", "א\"ר", "יצחק", "נפחא", "חובל", "עול", "של", "סנחריב", "מפני", "שמנו", "של", "חזקיהו", "שהיה", "דולק", "בבתי", "כנסיות", "ובבתי", "מדרשות"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak-nappaha» then decide ((attribution13.drop 18).take 2 = ["יצחק", "נפחא"]) else
  if p = «sennacherib» then decide ((attribution13.drop 23).take 1 = ["סנחריב"]) else
  if p = «isaiah» then decide ((attribution13.drop 0).take 1 = ["(ישעיהו"]) else
  false

theorem criterion (a b : Prop) :
    (participant «rabbi-yitzhak-nappaha» = true ∧
     participant «sennacherib» = true ∧
     participant «isaiah» = true) ∧
    ((∀ l p, test «hezekiah» a b l p → l ∧ p) ↔ a ∧ b) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    exact h a b (by simp [test])
  · simp [test] <;> grind

theorem boundary (a b : Prop) :
    (participant «rabbi-yitzhak-nappaha» = true ∧
     participant «sennacherib» = true ∧
     participant «isaiah» = true) ∧
    (test «hezekiah» a b True False ∧ ¬test «hezekiah» a b False True ↔ a ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.HezekiahSurveyScope
