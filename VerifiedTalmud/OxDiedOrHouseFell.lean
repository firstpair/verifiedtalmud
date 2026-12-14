import VerifiedTalmud.Catalog
/-! 139a:17–18. The first flag says he said “upon me”, the second that the ox died or the house fell. Only an obligation he took upon himself must be replaced. Wherever it is, it is in the treasury of the Merciful One, since the earth is the Lord’s; liability arises only when it is lost and he took it upon himself. -/
namespace Talmud.OxDiedOrHouseFell
open Catalog

def paragraph17 : List String := ["והתנן", "האומר", "שור", "זה", "עולה", "בית", "זה", "קרבן", "מת", "השור", "נפל", "הבית", "אינו", "חייב", "באחריותן", "שור", "זה", "עלי", "עולה", "בית", "זה", "עלי", "קרבן", "מת", "השור", "ונפל", "הבית", "חייב", "לשלם"]
def paragraph18 : List String := ["ה\"מ", "היכא", "דמת", "השור", "ונפל", "הבית", "חייב", "לשלם", "דליתנהו", "אבל", "היכא", "דאיתנהו", "כל", "היכא", "דאיתיה", "בבי", "גזא", "דרחמנא", "איתיה", "דכתיב", "לה'", "הארץ", "ומלואה"]

def words : List String := paragraph17 ++ paragraph18
abbrev mustReplace (onMe lost : Bool) : Bool := onMe && lost

theorem textualCase  :
    ((words.drop 15).take 14 = ["שור", "זה", "עלי", "עולה", "בית", "זה", "עלי", "קרבן", "מת", "השור", "ונפל", "הבית", "חייב", "לשלם"]) ∧
    (mustReplace true true = true ∧ mustReplace false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 41).take 7 = ["כל", "היכא", "דאיתיה", "בבי", "גזא", "דרחמנא", "איתיה"]) ∧
    (mustReplace a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OxDiedOrHouseFell
