import VerifiedTalmud.Catalog
/-! 79a:16–18. Count the original untithed status of the produce as a separate adverse consideration. Count only the present condition for maturity. The count describes this rebuttal and supplies no general evidentiary threshold. -/
namespace Talmud.TwoAdverseFactsAboutTheBarrel
open Catalog

def paragraph16 : List String := ["אבל", "לרבנן", "טבל", "למפרע", "שאני", "התם", "דאיכא", "למימר", "העמד", "טבל", "על", "חזקתו", "ואימר", "לא", "ניתקן"]
def paragraph17 : List String := ["אדרבה", "העמד", "יין", "על", "חזקתו", "ואימר", "לא", "החמיץ", "הרי", "החמיץ", "לפניך", "הכא", "נמי", "הרי", "היא", "בוגרת", "לפנינו", "השתא", "הוא", "דבגרה", "(הכא)", "נמי", "השתא", "הוא", "דאחמיץ"]
def paragraph18 : List String := ["התם", "תרתי", "לריעותא", "הכא", "חדא", "לריעותא", "הוא", "דאיכא"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev adverse (current prior : Bool) := current.toNat + prior.toNat

theorem textualCase (p : Bool) :
    ((words.drop 8).take 7 = ["העמד", "טבל", "על", "חזקתו", "ואימר", "לא", "ניתקן"] ∧
     (words.drop 16).take 10 = ["העמד", "יין", "על", "חזקתו", "ואימר", "לא", "החמיץ", "הרי", "החמיץ", "לפניך"]) ∧
    (adverse true p = 2 ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 26).take 6 = ["הכא", "נמי", "הרי", "היא", "בוגרת", "לפנינו"] ∧
     (words.drop 40).take 8 = ["התם", "תרתי", "לריעותא", "הכא", "חדא", "לריעותא", "הוא", "דאיכא"]) ∧
    (adverse true true = adverse true false + 1 ∧ adverse true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAdverseFactsAboutTheBarrel
