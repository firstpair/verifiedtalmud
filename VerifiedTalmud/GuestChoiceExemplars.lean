import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 10b:21. Elisha accepts hospitality and Samuel models independence. The teaching is variously attributed.
MODEL: Classify which example fits the guest’s wish and decision. No single obligatory course inferred.
-/
namespace Talmud.GuestChoiceExemplars
open Catalog

def test (v : Person) (willing takes : Prop) := v=«elisha» ∧ willing ∧ takes ∨ v=«samuel-(prophet)» ∧ ¬willing ∧ ¬takes

def attribution21 : List String := ["אמר", "אביי", "ואיתימא", "ר'", "יצחק", "הרוצה", "להנות", "יהנה", "כאלישע", "ושאינו", "רוצה", "להנות", "אל", "יהנה", "כשמואל", "הרמתי", "שנאמר", "(שמואל", "א", "ז,", "יז)", "ותשובתו", "הרמתה", "כי", "שם", "ביתו", "וא\"ר", "יוחנן", "שכל", "מקום", "שהלך", "שם", "ביתו", "עמו."]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution21.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-yitzhak» then decide ((attribution21.drop 3).take 2 = ["ר'", "יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution21.drop 26).take 2 = ["וא\"ר", "יוחנן"]) else
  false

theorem criterion (w t : Prop) :
    (participant «abaye» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((test «elisha» w t ∨ test «samuel-(prophet)» w t) ↔ (w ↔ t)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«elisha»,«samuel-(prophet)»] at * <;> grind

theorem boundary (w t : Prop) :
    (participant «abaye» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (test «elisha» w t ↔ test «samuel-(prophet)» (¬w) (¬t)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«elisha»,«samuel-(prophet)»] at * <;> grind

end Talmud.GuestChoiceExemplars
