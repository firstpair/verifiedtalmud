import VerifiedTalmud.Catalog
/-! 19b:11–12. The first tanna says thirty days; Rabban Shimon ben Gamliel says a month. The first flag marks the thirty-day view, the second a full month. Rav Pappa says that by the one who says “a month”, the court may add a deficient month of twenty-nine days or a full one of thirty, so people cannot count to Purim. -/
namespace Talmud.ThirtyDaysOrAMonthForTheLeapYear
open Catalog

def paragraph11 : List String := ["לא", "דכולי", "עלמא", "מצות", "הנוהגות", "בשני", "אין", "נוהגות", "בראשון", "והכא", "בעיבור", "שנה", "קמיפלגי", "דתניא", "כמה", "עיבור", "שנה", "ל'", "יום", "רשב\"ג", "אומר", "חדש"]
def paragraph12 : List String := ["מאי", "שנא", "ל'", "דידעי", "חדש", "נמי", "ידעי", "א\"ר", "פפא", "מ\"ד", "חדש", "רצה", "חדש", "רצה", "שלשים"]

def words : List String := paragraph11 ++ paragraph12
abbrev addedDays (thirty full : Bool) : Nat := if thirty then 30 else if full then 30 else 29

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 19).take 1 = ["רשב\"ג"]) else
  if p = «rav-pappa» then decide ((words.drop 29).take 2 = ["א\"ר", "פפא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 14).take 8 = ["כמה", "עיבור", "שנה", "ל'", "יום", "רשב\"ג", "אומר", "חדש"]) ∧
    (addedDays true f = 30) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 33).take 4 = ["רצה", "חדש", "רצה", "שלשים"]) ∧
    (addedDays false false = 29 ∧ addedDays false true = 30) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirtyDaysOrAMonthForTheLeapYear
