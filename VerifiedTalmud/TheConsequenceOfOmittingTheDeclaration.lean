import VerifiedTalmud.Catalog
/-! 15a:10. The model tests only the declaration about writing and signing, holding all other validity conditions fixed. A duty without invalidation would leave the document valid despite omission. The clarification rejects that reading. -/
namespace Talmud.TheConsequenceOfOmittingTheDeclaration
open Catalog

def words : List String := ["גמ׳", "הא", "תו", "ל\"ל", "הא", "תנא", "ליה", "חדא", "זימנא", "המביא", "גט", "ממדינת", "הים", "צריך", "שיאמר", "בפני", "נכתב", "ובפני", "נחתם", "אי", "מההיא", "הוה", "אמינא", "צריך", "ואי", "לא", "אמר", "כשר", "קמ\"ל:"]

abbrev valid416 (strict written signed : Bool) := !strict || (written && signed)

theorem textualCase (w s : Bool) :
    ((words.drop 9).take 10 = ["המביא", "גט", "ממדינת", "הים", "צריך", "שיאמר", "בפני", "נכתב", "ובפני", "נחתם"]) ∧
    (valid416 true w s = true ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (w s : Bool) :
    ((words.drop 19).take 10 = ["אי", "מההיא", "הוה", "אמינא", "צריך", "ואי", "לא", "אמר", "כשר", "קמ\"ל:"]) ∧
    (valid416 false w s ≠ valid416 true w s ↔ w = false ∨ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.TheConsequenceOfOmittingTheDeclaration
