import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 132a:16–18. Affordable means the offering meets the applicable means-based rule. Even an accepted reduced offering still requires daytime. The reply restores ordinary requirements. Restrict attention to priesthood and acute mourning once the offering and time are suitable. -/
namespace Talmud.AffordableOfferingAndTheDaytimeRequirement
open Catalog

def paragraph16 : List String := ["האי", "נמי", "מביום", "צוותו", "נפקא"]
def paragraph17 : List String := ["אע\"ג", "דנפקא", "מביום", "צוותו", "אצטריכא", "סד\"א", "הואיל", "וחס", "רחמנא", "עליה", "לאתויי", "בדלות", "בלילה", "נמי", "ליתי", "קמ\"ל"]
def paragraph18 : List String := ["מתקיף", "לה", "רבינא", "אלא", "מעתה", "יהא", "זר", "כשר", "בהן", "ויהא", "אונן", "כשר", "בהן", "הא", "אהדריה", "קרא"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev valid142 (affordable day priest mourning : Bool) := affordable && day && priest && !mourning


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph18.drop 2).take 1 = ["רבינא"]) else
  false

theorem textualCase (d : Bool) :
    (participant «ravina-unspecified» = true) ∧
    (((words.drop 11).take 10 = ["הואיל", "וחס", "רחמנא", "עליה", "לאתויי", "בדלות", "בלילה", "נמי", "ליתי", "קמ\"ל"]) ∧
    (valid142 true d true false = d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p m : Bool) :
    (participant «ravina-unspecified» = true) ∧
    (((words.drop 21).take 3 = ["מתקיף", "לה", "רבינא"] ∧
     (words.drop 26).take 11 = ["יהא", "זר", "כשר", "בהן", "ויהא", "אונן", "כשר", "בהן", "הא", "אהדריה", "קרא"]) ∧
    (valid142 true true p m = true ↔ p = true ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

end Talmud.AffordableOfferingAndTheDaytimeRequirement
