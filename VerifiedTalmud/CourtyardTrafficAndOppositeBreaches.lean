import VerifiedTalmud.Catalog
/-! 8a:19–20. Hold both the enclosure and public traffic fixed. For doubtful impurity use the traffic criterion, for Sabbath carrying the partitions. The restriction would allow only offset breaches. The continuation on 8b preserves private status even with aligned openings. -/
namespace Talmud.CourtyardTrafficAndOppositeBreaches
open Catalog

def paragraph19 : List String := ["והא", "נמי", "תנינא", "חצר", "שהרבים", "נכנסין", "לה", "בזו", "ויוצאין", "לה", "בזו", "רה\"ר", "לטומאה", "ורה\"י", "לשבת"]
def paragraph20 : List String := ["אי", "מהתם", "הוה", "אמינא", "הני", "מילי", "זה", "שלא", "כנגד", "זה"]

def words : List String := paragraph19 ++ paragraph20
abbrev public138 (purity traffic enclosed : Bool) := if purity then traffic else !enclosed
abbrev narrow138 (aligned : Bool) := !aligned

theorem textualCase  :
    ((words.drop 3).take 8 = ["חצר", "שהרבים", "נכנסין", "לה", "בזו", "ויוצאין", "לה", "בזו"] ∧
     (words.drop 11).take 4 = ["רה\"ר", "לטומאה", "ורה\"י", "לשבת"]) ∧
    (public138 true true true = true ∧ public138 false true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 15).take 10 = ["אי", "מהתם", "הוה", "אמינא", "הני", "מילי", "זה", "שלא", "כנגד", "זה"]) ∧
    (narrow138 a ≠ (!public138 false true true) ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CourtyardTrafficAndOppositeBreaches
