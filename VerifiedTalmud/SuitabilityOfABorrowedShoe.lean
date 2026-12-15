import VerifiedTalmud.Catalog
/-! 103b:4–5. Hold all suitability conditions fixed and compare the owner’s shoe with a borrowed shoe. Assume the remaining requirements. Test walking, majority coverage and presence of a heel separately. -/
namespace Talmud.SuitabilityOfABorrowedShoe
open Catalog

def paragraph4 : List String := ["חלצה", "במנעל", "שאינו", "שלו", "וכו':", "תנו", "רבנן", "נעלו", "אין", "לי", "אלא", "נעלו", "נעל", "של", "כל", "אדם", "מנין", "ת\"ל", "נעל", "נעל", "מכל", "מקום"]
def paragraph5 : List String := ["א\"כ", "מה", "ת\"ל", "נעלו", "נעלו", "הראוי", "לו", "פרט", "לגדול", "שאין", "יכול", "להלוך", "בו", "ופרט", "לקטן", "שאינו", "חופה", "רוב", "רגלו", "ופרט", "לסנדל", "המסוליים", "שאין", "לו", "עקב"]

def words : List String := paragraph4 ++ paragraph5
abbrev suitable (walk coversMajority heel : Bool) := walk && coversMajority && heel
abbrev valid (_owned walk coversMajority heel : Bool) := suitable walk coversMajority heel

theorem textualCase (w c h : Bool) :
    ((words.drop 12).take 10 = ["נעל", "של", "כל", "אדם", "מנין", "ת\"ל", "נעל", "נעל", "מכל", "מקום"]) ∧
    (valid true w c h = valid false w c h) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> cases h <;> decide

theorem consequence (w c h : Bool) :
    ((words.drop 26).take 3 = ["נעלו", "הראוי", "לו"] ∧
     (words.drop 29).take 6 = ["פרט", "לגדול", "שאין", "יכול", "להלוך", "בו"] ∧
     (words.drop 35).take 6 = ["ופרט", "לקטן", "שאינו", "חופה", "רוב", "רגלו"] ∧
     (words.drop 44).take 3 = ["שאין", "לו", "עקב"]) ∧
    (valid false w c h = false ↔ w = false ∨ c = false ∨ h = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> cases h <;> decide

end Talmud.SuitabilityOfABorrowedShoe
