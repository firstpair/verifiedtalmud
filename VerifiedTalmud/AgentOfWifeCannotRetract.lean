import VerifiedTalmud.Catalog
/-! 62b:1–2. The flag says whether the husband’s agent. No retraction. -/
namespace Talmud.AgentOfWifeCannotRetract
open Catalog

def paragraph1 : List String := ["מתני׳", "האומר", "התקבל", "גט", "זה", "לאשתי", "או", "הולך", "גט", "זה", "לאשתי", "אם", "רצה", "לחזור", "יחזור", "האשה", "שאמרה", "התקבל", "לי", "גיטי", "אם", "רצה", "לחזור", "לא", "יחזור"]
def paragraph2 : List String := ["לפיכך", "אם", "אמר", "לו", "הבעל", "אי", "איפשי", "שתקבל", "לה", "אלא", "הולך", "ותן", "לה", "אם", "רצה", "לחזור", "יחזור"]

def words : List String := paragraph1 ++ paragraph2
abbrev retract3933 (husbandsAgent : Bool) : Bool := husbandsAgent

theorem textualCase  :
    ((words.drop 1).take 5 = ["האומר", "התקבל", "גט", "זה", "לאשתי"]) ∧
    (retract3933 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 10 = ["האשה", "שאמרה", "התקבל", "לי", "גיטי", "אם", "רצה", "לחזור", "לא", "יחזור"]) ∧
    (retract3933 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgentOfWifeCannotRetract
