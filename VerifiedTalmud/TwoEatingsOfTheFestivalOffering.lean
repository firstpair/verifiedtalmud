import VerifiedTalmud.Catalog
/-! 6a:11–12. The festival offering is eaten by the altar and by people; the burnt offering of appearance goes wholly to the altar. The flags record whether each offering was brought before the revelation at Sinai. -/
namespace Talmud.TwoEatingsOfTheFestivalOffering
open Catalog

def paragraph11 : List String := ["ובית", "הלל", "מאי", "טעמא", "לא", "אמרי", "כבית", "שמאי", "דקא", "אמרת", "ראייה", "עדיפא", "דעולה", "כולה", "לגבוה", "אדרבה", "חגיגה", "עדיפא", "דאית", "בה", "שתי", "אכילות", "ודקא", "אמרת", "נילף", "מעצרת", "דנין", "קרבן", "יחיד", "מקרבן", "יחיד", "ואין", "דנין", "קרבן", "יחיד", "מקרבן", "צבור"]
def paragraph12 : List String := ["ובית", "שמאי", "מ\"ט", "לא", "אמרי", "כבית", "הלל", "דקאמרת", "חגיגה", "עדיפא", "דישנה", "לפני", "הדיבור", "ראייה", "נמי", "ישנה", "לפני", "הדיבור"]

def words : List String := paragraph11 ++ paragraph12
abbrev consumers (festivalOffering : Bool) : Nat := if festivalOffering then 2 else 1
abbrev distinctive (festivalBefore appearanceBefore : Bool) := festivalBefore && !appearanceBefore

theorem textualCase  :
    ((words.drop 16).take 6 = ["חגיגה", "עדיפא", "דאית", "בה", "שתי", "אכילות"]) ∧
    (consumers true = 2 ∧ consumers false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 50).take 5 = ["ראייה", "נמי", "ישנה", "לפני", "הדיבור"]) ∧
    (distinctive true r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoEatingsOfTheFestivalOffering
