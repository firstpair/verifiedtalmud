import VerifiedTalmud.Catalog
/-! 17a:8–10. Read the conjunction in the opening clause literally. The following list has separate wording about lime. Use the stated one-handbreadth offset from the wider lower edge in both examples. -/
namespace Talmud.MillAndOvenReferenceEdges
open Catalog

def paragraph8 : List String := ["מתני׳", "לא", "יחפור", "אדם", "בור", "סמוך", "לבורו", "של", "חבירו", "ולא", "שיח", "ולא", "מערה", "ולא", "אמת", "המים", "ולא", "נברכת", "כובסין", "אא\"כ", "הרחיק", "מכותל", "חבירו", "שלשה", "טפחים", "וסד", "בסיד"]
def paragraph9 : List String := ["ומרחיקים", "את", "הגפת", "ואת", "הזבל", "ואת", "המלח", "ואת", "הסיד", "ואת", "הסלעים", "מכותלו", "של", "חבירו", "שלשה", "טפחים", "(או)", "סד", "בסיד", "מרחיקין", "את", "הזרעים", "ואת", "המחרישה", "ואת", "מי", "רגלים", "מן", "הכותל", "שלשה", "טפחים"]
def paragraph10 : List String := ["ומרחיקין", "את", "הריחים", "שלשה", "מן", "השכב", "שהן", "ארבעה", "מן", "הרכב", "ואת", "התנור", "שלשה", "מן", "הכליא", "שהן", "ארבעה", "מן", "השפה:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev excavation (gap : Nat) (lime : Bool) := gap ≥ 3 ∧ lime = true
abbrev upperGap (lower : Nat) := lower + 1

theorem textualCase  :
    ((words.drop 23).take 4 = ["שלשה", "טפחים", "וסד", "בסיד"]) ∧
    (excavation 3 true ∧ ¬ excavation 3 false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 61).take 7 = ["שלשה", "מן", "השכב", "שהן", "ארבעה", "מן", "הרכב"] ∧
     (words.drop 70).take 7 = ["שלשה", "מן", "הכליא", "שהן", "ארבעה", "מן", "השפה:"]) ∧
    ((upperGap n ≥ 4 ↔ n ≥ 3) ∧ (upperGap n = 4 ↔ n = 3)) := by
  refine ⟨by decide, ?_⟩
  unfold upperGap
  omega

end Talmud.MillAndOvenReferenceEdges
