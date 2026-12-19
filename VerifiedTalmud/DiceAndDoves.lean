import VerifiedTalmud.Catalog
/-! 25a:16–17. Same as dice. Asked. -/
namespace Talmud.DiceAndDoves
open Catalog

def paragraph16 : List String := ["ומאן", "דאמר", "ארא", "מאי", "טעמא", "לא", "אמר", "אי", "תקדמיה", "יונך", "ליון", "אמר", "לך", "היינו", "משחק", "בקוביא"]
def paragraph17 : List String := ["ואידך"]

def words : List String := paragraph16 ++ paragraph17
abbrev dice4369 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 4 = ["אי", "תקדמיה", "יונך", "ליון"]) ∧
    (dice4369 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 1 = ["ואידך"]) ∧
    (dice4369 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DiceAndDoves
