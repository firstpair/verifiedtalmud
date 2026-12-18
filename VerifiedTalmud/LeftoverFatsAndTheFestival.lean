import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 59b:6–8. The fats may stay through the night only when they were left over: the blood was sprinkled by day and there was no time to burn them before the afternoon offering. The first flag says they were left over, the second that there was no time by day. A weekday offering is not burned on a Festival, yet the fats of a Paschal lamb slaughtered on a weekday eve would be burned on the Festival night. The first flag says the offering belongs to a weekday, the second that it is burned on a Festival. The Hebrew says Rav Safra asked “לרב”; Rav Safra lived after Rav, so the addressee is left unnamed. -/
namespace Talmud.LeftoverFatsAndTheFestival
open Catalog

def paragraph6 : List String := ["רב", "כהנא", "רמי", "כתיב", "(שמות", "כג,", "יח)", "לא", "ילין", "חלב", "חגי", "עד", "בקר", "עד", "בוקר", "הוא", "דלא", "ילין", "הא", "כל", "הלילה", "כולה", "ילין", "וכתיב", "(ויקרא", "ו,", "ה)", "והקטיר", "עליה", "חלבי", "השלמים", "עליה", "השלם", "כל", "הקרבנות", "כולן"]
def paragraph7 : List String := ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "כשנתותרו"]
def paragraph8 : List String := ["רמי", "לי'", "רב", "ספרא", "לרב", "כתיב", "(שמות", "לד,", "כה)", "לא", "ילין", "לבקר", "זבח", "חג", "הפסח", "לבקר", "הוא", "דלא", "ילין", "הא", "כל", "הלילה", "ילין", "והכתיב", "(במדבר", "כח,", "י)", "עולת", "שבת", "בשבתו", "ולא", "עולת", "חול", "בשבת", "ולא", "עולת", "חול", "ביום", "טוב"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev mayBurnAtNight (leftOver noTimeByDay : Bool) : Bool := leftOver && noTimeByDay
abbrev weekdayOfferingAllowed (weekdayOffering festival : Bool) : Bool := !(weekdayOffering && festival)

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 45).take 2 = ["רב", "ספרא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph6.drop 0).take 3 = ["רב", "כהנא", "רמי"]) else
  false

theorem textualCase (n : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-safra» = true ∧
     (words.drop 36).take 7 = ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "כשנתותרו"]) ∧
    (mayBurnAtNight true true = true ∧ mayBurnAtNight false n = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (f : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-safra» = true ∧
     (words.drop 77).take 5 = ["ולא", "עולת", "חול", "ביום", "טוב"]) ∧
    (weekdayOfferingAllowed true true = false ∧ weekdayOfferingAllowed false f = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LeftoverFatsAndTheFestival
