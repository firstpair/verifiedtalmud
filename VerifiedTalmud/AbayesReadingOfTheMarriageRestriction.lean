import VerifiedTalmud.Catalog
/-! 36a:13. Consider marriage to another man in the case discussed. A marriage restriction alone does not rule out halitza. Assume the waiting period described in the aligned explanation and no other bar. -/
namespace Talmud.AbayesReadingOfTheMarriageRestriction
open Catalog

def words : List String := ["א\"ל", "אביי", "מידי", "לא", "תחלוץ", "ולא", "תתייבם", "קתני", "לא", "תנשא", "ולא", "תתייבם", "קתני", "בלא", "חליצה", "אבל", "אי", "חליץ", "לה", "הכי", "נמי", "דשריא"]

abbrev freeToMarry (waited released : Bool) := waited && released

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 13 = ["א\"ל", "אביי", "מידי", "לא", "תחלוץ", "ולא", "תתייבם", "קתני", "לא", "תנשא", "ולא", "תתייבם", "קתני"] ∧
     (words.drop 13).take 2 = ["בלא", "חליצה"]) ∧
    (freeToMarry w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 15).take 7 = ["אבל", "אי", "חליץ", "לה", "הכי", "נמי", "דשריא"]) ∧
    (freeToMarry w true ≠ freeToMarry w false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AbayesReadingOfTheMarriageRestriction
