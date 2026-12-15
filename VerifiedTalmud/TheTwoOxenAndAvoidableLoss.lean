import VerifiedTalmud.Catalog
/-! 28a:4–7. Measure harm in twice a whole unit and assume the relevant award can be collected in full. The reply takes removal of the lower animal as an available alternative. Model only the stated ground of avoidability. -/
namespace Talmud.TheTwoOxenAndAvoidableLoss
open Catalog

def paragraph4 : List String := ["ת\"ש", "שור", "שעלה", "ע\"ג", "חבירו", "להורגו", "ובא", "בעל", "התחתון", "ושמט", "את", "שלו", "ונפל", "עליון", "ומת", "פטור", "מאי", "לאו", "במועד", "דליכא", "פסידא"]
def paragraph5 : List String := ["לא", "בתם", "דאיכא", "פסידא"]
def paragraph6 : List String := ["אי", "הכי", "אימא", "סיפא", "דחפו", "לעליון", "ומת", "חייב", "ואי", "בתם", "אמאי", "חייב"]
def paragraph7 : List String := ["שהיה", "לו", "לשמטו", "ולא", "שמטו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev uncovered (tam : Bool) (half : Nat) := 2*half - (if tam then half else 2*half)
abbrev avoidable (pushed alternative : Bool) := pushed && alternative

theorem textualCase (h : Nat) :
    ((words.drop 9).take 7 = ["ושמט", "את", "שלו", "ונפל", "עליון", "ומת", "פטור"] ∧
     (words.drop 16).take 5 = ["מאי", "לאו", "במועד", "דליכא", "פסידא"] ∧
     (words.drop 21).take 4 = ["לא", "בתם", "דאיכא", "פסידא"]) ∧
    (uncovered true h > uncovered false h ↔ h > 0) := by
  refine ⟨by decide, ?_⟩
  unfold uncovered; simp; omega

theorem consequence (p : Bool) :
    ((words.drop 29).take 4 = ["דחפו", "לעליון", "ומת", "חייב"] ∧
     (words.drop 37).take 5 = ["שהיה", "לו", "לשמטו", "ולא", "שמטו"]) ∧
    (avoidable p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheTwoOxenAndAvoidableLoss
