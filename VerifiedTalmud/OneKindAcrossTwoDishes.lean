import VerifiedTalmud.Catalog
/-! 12b:17. Reconstruct the objection about two half measures in one lapse under the proposed dish-sensitive interpretation. Compare the proposed test to a kind-only test with a single dish. -/
namespace Talmud.OneKindAcrossTwoDishes
open Catalog

def words : List String := ["מדסיפא", "מין", "אחד", "ושני", "תמחויין", "רישא", "מין", "אחד", "ותמחוי", "אחד", "פשיטא"]

abbrev combines2057 (sameKind sameDish : Bool) := sameKind && sameDish

theorem textualCase (k : Bool) :
    ((words.drop 0).take 5 = ["מדסיפא", "מין", "אחד", "ושני", "תמחויין"] ∧
     (words.drop 5).take 5 = ["רישא", "מין", "אחד", "ותמחוי", "אחד"]) ∧
    (combines2057 k true ≠ combines2057 k false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    ((words.drop 5).take 6 = ["רישא", "מין", "אחד", "ותמחוי", "אחד", "פשיטא"]) ∧
    (combines2057 k true = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.OneKindAcrossTwoDishes
