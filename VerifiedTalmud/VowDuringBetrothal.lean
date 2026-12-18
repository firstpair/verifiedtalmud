import VerifiedTalmud.Catalog
/-! 70b:8–9. The flag says whether it is a blemish. Only for blemishes. -/
namespace Talmud.VowDuringBetrothal
open Catalog

def paragraph8 : List String := ["ואיבעית", "אימא", "שהדירה", "כשהיא", "ארוסה", "ונישאת", "נישאת", "הא", "סברה", "וקבלה", "דאמרה", "כסבורה", "אני", "שאני", "יכולה", "לקבל", "עכשיו", "אין", "אני", "יכולה", "לקבל"]
def paragraph9 : List String := ["אימר", "דאמרינן", "הכי", "גבי", "מומין", "לענין", "מזוני", "מי", "אמרינן", "הכי", "אלא", "מחוורתא", "כדשנינן", "מעיקרא:"]

def words : List String := paragraph8 ++ paragraph9
abbrev mustDivorce3350 (blemish : Bool) : Bool := blemish

theorem textualCase  :
    ((words.drop 0).take 6 = ["ואיבעית", "אימא", "שהדירה", "כשהיא", "ארוסה", "ונישאת"]) ∧
    (mustDivorce3350 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 5 = ["אימר", "דאמרינן", "הכי", "גבי", "מומין"]) ∧
    (mustDivorce3350 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VowDuringBetrothal
