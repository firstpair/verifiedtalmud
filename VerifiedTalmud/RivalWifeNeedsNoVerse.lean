import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8a:18–19. The first flag marks a positive command (levirate marriage), the second a prohibition carrying excision. The command does not override such a prohibition. The first flag marks a relation punished by excision, the second a rival wife who shares that prohibition. Then the rival too needs no verse. -/
namespace Talmud.RivalWifeNeedsNoVerse
open Catalog

def paragraph18 : List String := ["ומאי", "שנא", "ערוה", "דלא", "צריכא", "קרא", "דאין", "עשה", "דוחה", "לא", "תעשה", "שיש", "בו", "כרת", "צרה", "נמי", "לא", "תיבעי", "קרא", "משום", "דאין", "עשה", "דוחה", "לא", "תעשה", "שיש", "בו", "כרת"]
def paragraph19 : List String := ["א\"ל", "רב", "אחא", "בר", "ביבי", "מר", "לרבינא", "ה\"ק", "משמיה", "דרבא", "צרה", "נמי", "לא", "איצטריך", "קרא", "כי", "איצטריך", "קרא"]

def words : List String := paragraph18 ++ paragraph19
abbrev overrides (positive karet : Bool) := positive && !karet
abbrev needsVerse (relationKaret rivalShares : Bool) := !(relationKaret && rivalShares)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 33).take 2 = ["מר", "לרבינא"]) else
  if p = «rava» then decide ((words.drop 36).take 2 = ["משמיה", "דרבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-aha-b-beivai-mar» then decide ((paragraph19.drop 1).take 5 = ["רב", "אחא", "בר", "ביבי", "מר"]) else
  false

theorem textualCase (p : Bool) :
    (participant «rav-aha-b-beivai-mar» = true) ∧
    ((inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 8 = ["דאין", "עשה", "דוחה", "לא", "תעשה", "שיש", "בו", "כרת"]) ∧
    (overrides p true = false ∧ overrides true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (participant «rav-aha-b-beivai-mar» = true) ∧
    ((inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 38).take 5 = ["צרה", "נמי", "לא", "איצטריך", "קרא"]) ∧
    (needsVerse true true = false ∧ needsVerse false r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RivalWifeNeedsNoVerse
