import VerifiedTalmud.Catalog
/-! 9a:16–17. Represent touching alone by zero carried. Compare it with carrying a positive quantity under the proposed measure reading. The closing question challenges the basis for a measure. Compare two candidate tests without deciding the answer. -/
namespace Talmud.CarryingTheSprinklingMeasure
open Catalog

def paragraph16 : List String := ["והכתיב", "מזה", "והכתיב", "נוגע", "ועוד", "מזה", "בעי", "כבוס", "נוגע", "לא", "בעי", "כבוס", "אלא", "מאי", "מזה", "נושא"]
def paragraph17 : List String := ["וליכתוב", "נושא", "קמ\"ל", "דעד", "דדרי", "כשיעור", "הזאה", "הניחא", "למ\"ד", "הזאה", "צריכה", "שיעור", "אלא", "למ\"ד", "אין", "צריכה", "שיעור", "מאי", "איכא", "למימר"]

def words : List String := paragraph16 ++ paragraph17
abbrev wash2012 (carried measure : Nat) := 0 < carried ∧ measure ≤ carried

theorem textualCase (c m : Nat) :
    ((words.drop 5).take 11 = ["מזה", "בעי", "כבוס", "נוגע", "לא", "בעי", "כבוס", "אלא", "מאי", "מזה", "נושא"]) ∧
    (0 < m → ((wash2012 c m ∧ ¬ wash2012 0 m) ↔ m ≤ c)) := by
  refine ⟨by decide, ?_⟩
  unfold wash2012
  omega

theorem consequence (c m : Nat) :
    ((words.drop 19).take 4 = ["דעד", "דדרי", "כשיעור", "הזאה"] ∧
     (words.drop 28).take 8 = ["אלא", "למ\"ד", "אין", "צריכה", "שיעור", "מאי", "איכא", "למימר"]) ∧
    ((wash2012 c 0 ∧ ¬ wash2012 c m) ↔ 0 < c ∧ c < m) := by
  refine ⟨by decide, ?_⟩
  unfold wash2012
  omega

end Talmud.CarryingTheSprinklingMeasure
