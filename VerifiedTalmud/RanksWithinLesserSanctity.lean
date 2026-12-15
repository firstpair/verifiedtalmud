import VerifiedTalmud.Catalog
/-! 11b:12–13. Model the scope of the comparison alone. Cross indicates different major orders. Contrast the proposed narrow reading with recognition of a ranked pair of lesser offerings. -/
namespace Talmud.RanksWithinLesserSanctity
open Catalog

def paragraph12 : List String := ["אלא", "מאי", "קמ\"ל", "גבוה", "ונמוך", "קמ\"ל", "תנינא", "כיצד", "קדשי", "קדשים", "ששחטן", "לשם", "קדשים", "קלים", "כו'"]
def paragraph13 : List String := ["מהו", "דתימא", "קדשי", "קדשים", "וקדשים", "קלים", "הוא", "דאיכא", "גבוה", "ונמוך", "אבל", "קלים", "וקלים", "לא"]

def words : List String := paragraph12 ++ paragraph13
abbrev distinguishes (cross withinLesser : Bool) := cross || withinLesser

theorem textualCase (w : Bool) :
    ((words.drop 3).take 3 = ["גבוה", "ונמוך", "קמ\"ל"] ∧
     (words.drop 8).take 6 = ["קדשי", "קדשים", "ששחטן", "לשם", "קדשים", "קלים"]) ∧
    (distinguishes true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c : Bool) :
    ((words.drop 15).take 14 = ["מהו", "דתימא", "קדשי", "קדשים", "וקדשים", "קלים", "הוא", "דאיכא", "גבוה", "ונמוך", "אבל", "קלים", "וקלים", "לא"]) ∧
    (distinguishes c true ≠ distinguishes c false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RanksWithinLesserSanctity
