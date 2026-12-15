import VerifiedTalmud.Catalog
/-! 33a:10–11. The first ground is reversal for error in an explicit ruling. The fallback concerns an expert’s exemption from payment for a discretionary error. The two branches use different remedies. The conclusion asserts only that at least one is available. -/
namespace Talmud.ReversalAndThePublicExpertExemption
open Catalog

def paragraph10 : List String := ["ואי", "איתא", "לימא", "ליה", "טועה", "בדבר", "משנה", "אתה", "וטועה", "בדבר", "משנה", "חוזר"]
def paragraph11 : List String := ["חדא", "ועוד", "קאמר", "חדא", "דטועה", "בדבר", "משנה", "אתה", "וטועה", "בדבר", "משנה", "חוזר", "ועוד", "אי", "נמי", "בשיקול", "הדעת", "טעית", "מומחה", "לרבים", "אתה", "וכל", "המומחה", "לרבים", "פטור", "מלשלם"]

def words : List String := paragraph10 ++ paragraph11
abbrev reverse63 (explicitRule : Bool) := explicitRule
abbrev defense63 (explicitRule expert : Bool) := reverse63 explicitRule || (!explicitRule && expert)

theorem textualCase (r e : Bool) :
    ((words.drop 4).take 8 = ["טועה", "בדבר", "משנה", "אתה", "וטועה", "בדבר", "משנה", "חוזר"] ∧
     (words.drop 12).take 3 = ["חדא", "ועוד", "קאמר"]) ∧
    (defense63 r e ≠ reverse63 r ↔ r = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases e <;> decide

theorem consequence (r : Bool) :
    ((words.drop 24).take 14 = ["ועוד", "אי", "נמי", "בשיקול", "הדעת", "טעית", "מומחה", "לרבים", "אתה", "וכל", "המומחה", "לרבים", "פטור", "מלשלם"]) ∧
    (defense63 r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReversalAndThePublicExpertExemption
