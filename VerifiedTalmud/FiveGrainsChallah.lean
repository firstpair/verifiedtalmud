import VerifiedTalmud.Catalog
/-! 70a:16–17. Join together for challah and new-crop rules. Two wheat-type, three barley-type. -/
namespace Talmud.FiveGrainsChallah
open Catalog

def paragraph16 : List String := ["מתני׳", "החיטין", "והשעורין", "והכוסמין", "והשיבולת", "שועל", "והשיפון", "הרי", "אלו", "חייבין", "בחלה", "ומצטרפין", "זה", "עם", "זה", "ואסורים", "בחדש", "מלפני", "הפסח", "ומלקצור", "מלפני", "העומר", "אם", "השרישו", "קודם", "לעומר", "העומר", "מתירן", "ואם", "לאו", "אסורין", "עד", "שיבא", "העומר", "הבא:"]
def paragraph17 : List String := ["גמ׳", "תנא", "כוסמין", "מין", "חיטים", "שיבולת", "שועל", "ושיפון", "מין", "שעורין", "כוסמין"]

def words : List String := paragraph16 ++ paragraph17
abbrev grainCount4450 : Nat := 5
abbrev wheatKind4450 : Nat := 2
abbrev barleyKind4450 : Nat := 3

theorem textualCase  :
    ((words.drop 1).take 6 = ["החיטין", "והשעורין", "והכוסמין", "והשיבולת", "שועל", "והשיפון"]) ∧
    (grainCount4450 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 8 = ["כוסמין", "מין", "חיטים", "שיבולת", "שועל", "ושיפון", "מין", "שעורין"]) ∧
    (wheatKind4450 + barleyKind4450 = grainCount4450) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveGrainsChallah
