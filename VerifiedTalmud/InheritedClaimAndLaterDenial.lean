import VerifiedTalmud.Catalog
/-! 38b:11–12. Fifty is strictly partial against a hundred. The text instead gives the analogy to returning lost property as the reason for exemption. Compare repayment with denying the original debt altogether. Only repayment preserves the earlier acknowledgment while explaining the zero balance. -/
namespace Talmud.InheritedClaimAndLaterDenial
open Catalog

def paragraph11 : List String := ["מנה", "לאבא", "בידך", "אין", "לך", "בידי", "אלא", "נ'", "דינר", "פטור", "מפני", "שהוא", "כמשיב", "אבידה"]
def paragraph12 : List String := ["מנה", "לי", "בידך", "אמר", "לו", "הן", "למחר", "אמר", "לו", "תנהו", "לי", "נתתיו", "לך", "פטור", "אין", "לך", "בידי", "חייב"]

def words : List String := paragraph11 ++ paragraph12
abbrev partial135 (admitted : Nat) := 0 < admitted ∧ admitted < 100
abbrev consistent135 (paid deniesOriginal : Bool) := paid && !deniesOriginal

theorem textualCase  :
    ((words.drop 0).take 3 = ["מנה", "לאבא", "בידך"] ∧
     (words.drop 6).take 8 = ["אלא", "נ'", "דינר", "פטור", "מפני", "שהוא", "כמשיב", "אבידה"]) ∧
    (partial135 50 ∧ 100 - 50 = 50 ∧ paragraph11.drop 9 = ["פטור","מפני","שהוא","כמשיב","אבידה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["מנה", "לי", "בידך", "אמר", "לו", "הן"] ∧
     (words.drop 25).take 7 = ["נתתיו", "לך", "פטור", "אין", "לך", "בידי", "חייב"]) ∧
    (consistent135 true false = true ∧ consistent135 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InheritedClaimAndLaterDenial
