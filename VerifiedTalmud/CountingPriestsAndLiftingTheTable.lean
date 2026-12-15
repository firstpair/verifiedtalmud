import VerifiedTalmud.Catalog
/-! 7b:1–3. A list of rites alone need not count every assistant. Assume a separate assistant would lift the table. Assume a complete personnel count and transfer the conclusion about lifting from table to vessel as in the passage. -/
namespace Talmud.CountingPriestsAndLiftingTheTable
open Catalog

def paragraph1 : List String := ["ואילו", "מגביה", "את", "השולחן", "לא", "קתני"]
def paragraph2 : List String := ["לאו", "אמרת", "התם", "סדר", "עבודות", "נקט", "ה\"נ", "סדר", "עבודות", "נקט"]
def paragraph3 : List String := ["מי", "דמי", "התם", "לא", "נחית", "למניינא", "דכהנים", "הכא", "נחית", "למניינא", "דכהנים", "אם", "איתא", "ליתני", "מגביה", "אלא", "שמע", "מינה", "קומצין", "מכלי", "שעל", "גבי", "קרקע", "ש\"מ"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev completeList (counts liftNeeded lifterListed : Bool) := !counts || !liftNeeded || lifterListed

theorem textualCase (l : Bool) :
    ((words.drop 0).take 6 = ["ואילו", "מגביה", "את", "השולחן", "לא", "קתני"] ∧
     (words.drop 9).take 3 = ["סדר", "עבודות", "נקט"]) ∧
    (completeList false l false = true ∧ completeList false l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 23).take 4 = ["הכא", "נחית", "למניינא", "דכהנים"] ∧
     (words.drop 34).take 5 = ["קומצין", "מכלי", "שעל", "גבי", "קרקע"]) ∧
    (completeList true l false = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.CountingPriestsAndLiftingTheTable
