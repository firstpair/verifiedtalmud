import VerifiedTalmud.Catalog
/-! 39b:10. The first flag marks a garment of the same kind as the strings, the second strings of wool or linen. Silk strings exempt a garment of their kind and not one of another kind. The flags are as before. If the obligation were by Torah law, only wool and linen would exempt, and they exempt whatever the kind of the garment. -/
namespace Talmud.SilkStringsExemptOnlyTheirKind
open Catalog

def words : List String := ["הכי", "נמי", "מסתברא", "דקתני", "סיפא", "הן", "במינן", "פוטרין", "שלא", "במינן", "אין", "פוטרין", "אי", "אמרת", "בשלמא", "דרבנן", "היינו", "דמיפטרו", "במינן", "אלא", "אי", "אמרת", "דאורייתא", "צמר", "ופשתים", "הוא", "דפטר"]

abbrev exempts (sameKind woolOrLinen : Bool) : Bool := sameKind || woolOrLinen

theorem textualCase (w : Bool) :
    ((words.drop 5).take 7 = ["הן", "במינן", "פוטרין", "שלא", "במינן", "אין", "פוטרין"]) ∧
    (exempts true w = true ∧ exempts false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    ((words.drop 19).take 8 = ["אלא", "אי", "אמרת", "דאורייתא", "צמר", "ופשתים", "הוא", "דפטר"]) ∧
    (exempts s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SilkStringsExemptOnlyTheirKind
