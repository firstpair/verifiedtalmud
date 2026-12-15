import VerifiedTalmud.Catalog
/-! 71a:8–9. The numbers are verses of Leviticus 16 and the verse where the order breaks (25, the fat burned before the bull and goat). Except from this verse onward. -/
namespace Talmud.PassageInOrderExceptFromThisVerse
open Catalog

def paragraph8 : List String := ["וכל", "הפרשה", "כולה", "נאמרה", "על", "הסדר", "והא", "קראי", "כתיבי", "(ויקרא", "טז,", "כה)", "ואת", "חלב", "החטאת", "יקטיר", "המזבחה", "והדר", "ואת", "פר", "החטאת", "ואת", "שעיר", "החטאת", "ואילו", "אנן", "תנן", "הרואה", "את", "כהן", "גדול", "כשהוא", "קורא", "אינו", "רואה", "פר", "ושעיר", "הנשרפין", "ואילו", "אמורי", "חטאת", "בתר", "הכי", "מקטיר", "להו"]
def paragraph9 : List String := ["אימא", "חוץ", "מפסוק", "זה", "ואילך"]

def words : List String := paragraph8 ++ paragraph9
abbrev inOrder (verse cutoff : Nat) : Bool := decide (verse < cutoff)

theorem textualCase  :
    ((words.drop 0).take 6 = ["וכל", "הפרשה", "כולה", "נאמרה", "על", "הסדר"]) ∧
    (inOrder 24 25 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 5 = ["אימא", "חוץ", "מפסוק", "זה", "ואילך"]) ∧
    (inOrder 25 25 = false ∧ inOrder 30 25 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PassageInOrderExceptFromThisVerse
