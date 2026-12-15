import VerifiedTalmud.Catalog
/-! 74b:1. The first flag marks a case that is only a doubt between wild and domestic animal, the second a creature of its own kind. A verse is needed to include a creature of its own kind. A verse is not needed to include a mere doubt, so the derivation of Rav Idi bar Avin (left unnamed: the catalog’s two entries for him cannot yet be told apart) shows that the koy is its own kind. -/
namespace Talmud.KoyAsAKindOfItsOwn
open Catalog

def words : List String := ["כוי", "בריה", "בפני", "עצמה", "היא", "דאי", "לא", "תימא", "הכי", "הא", "דאמר", "רב", "אידי", "בר", "אבין", "אף", "כל", "לאתויי", "כוי", "כוי", "ספיקא", "הוא", "איצטריך", "קרא", "לרבויי", "ספיקא", "אלא", "בריה", "שאני", "הכא", "נמי", "בריה", "שאני"]

abbrev needsVerse (merelyDoubtful ownKind : Bool) : Bool := ownKind || !merelyDoubtful

theorem textualCase (d : Bool) :
    ((words.drop 0).take 5 = ["כוי", "בריה", "בפני", "עצמה", "היא"]) ∧
    (needsVerse d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (x : Bool) :
    ((words.drop 22).take 4 = ["איצטריך", "קרא", "לרבויי", "ספיקא"]) ∧
    (needsVerse true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.KoyAsAKindOfItsOwn
