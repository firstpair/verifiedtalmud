import VerifiedTalmud.Catalog
/-! 10a:1. The omer and the sota offering supply barley precedents. In the proposed conditional reading the speaker would accept only such an offering, leaving ordinary wheat due in the lentil case alone. Compare the conditional alternative with upholding the first commitment in the argument at the page break. This comparison does not resolve every formulation of a mistaken vow. -/
namespace Talmud.BarleyExamplesAndAWheatObligation
open Catalog

def words : List String := ["או", "כמנחת", "סוטה", "תקדוש", "אי", "לא", "לא", "קמ\"ל", "דמייתי", "מן", "החיטים:"]

def context9bp10 : List String := ["את", "מ\"ט", "קא", "הדרת", "בך", "משום", "דלא", "קתני", "מן", "העדשים", "דלמא", "לא", "מיבעיא", "קאמר", "לא", "מיבעי'", "כי", "אמר", "מעדשים", "דמייתי", "מנחה", "מעלייתא", "דאיכא", "למימר", "מיהדר", "הוא", "דהדר", "ביה", "ותפוס", "לשון", "ראשון", "אלא", "כי", "אמר", "מן", "השעורין", "ודאי", "דהכי", "קאמר", "אי", "קדשה", "כמנחת", "העומר"]
inductive Material where
  | lentils | barley
  deriving DecidableEq
def specialAnalogy (x : Material) := x == .barley
def wheat (forceCondition : Bool) (x : Material) := !(forceCondition && specialAnalogy x)

theorem textualCase (x : Material) :
    ((words.drop 0).take 7 = ["או", "כמנחת", "סוטה", "תקדוש", "אי", "לא", "לא"]) ∧
    (((context9bp10.drop 16).take 6 = ["כי", "אמר", "מעדשים", "דמייתי", "מנחה", "מעלייתא"] ∧ (context9bp10.drop 31).take 12 = ["אלא", "כי", "אמר", "מן", "השעורין", "ודאי", "דהכי", "קאמר", "אי", "קדשה", "כמנחת", "העומר"]) ∧ (wheat true x = false ↔ x = .barley)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Material) :
    ((words.drop 7).take 4 = ["קמ\"ל", "דמייתי", "מן", "החיטים:"]) ∧
    (((context9bp10.drop 16).take 6 = ["כי", "אמר", "מעדשים", "דמייתי", "מנחה", "מעלייתא"] ∧ (context9bp10.drop 31).take 12 = ["אלא", "כי", "אמר", "מן", "השעורין", "ודאי", "דהכי", "קאמר", "אי", "קדשה", "כמנחת", "העומר"]) ∧ (wheat true x ≠ wheat false x ↔ x = .barley)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.BarleyExamplesAndAWheatObligation
