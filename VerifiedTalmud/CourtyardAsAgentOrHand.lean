import VerifiedTalmud.Catalog
/-! 10b:16–17. The flags mark that the agent is liable and that he has a choice. Where the agent is not subject to liability, the sender is liable. The flags mark agent liability and choice. The baraita derives roof, courtyard and enclosure from the hand; a liable agent with choice clears the sender. -/
namespace Talmud.CourtyardAsAgentOrHand
open Catalog

def paragraph16 : List String := ["להך", "לישנא", "דאמר", "כל", "היכא", "דאי", "בעי", "עביד", "אי", "בעי", "לא", "עביד", "לא", "מיחייב", "שולחו", "ה\"נ", "אי", "בעי", "עביד", "אי", "בעי", "לא", "עביד", "לא", "מיחייב", "שולחן", "להך", "לישנא", "דאמרת", "כל", "היכא", "דשליח", "לאו", "בר", "חיובא", "מיחייב", "שולחו", "הני", "נמי", "כיון", "דלאו", "בני", "חיובא", "נינהו", "מיחייב", "שולחן"]
def paragraph17 : List String := ["ומי", "איכא", "למ\"ד", "חצר", "לאו", "משום", "ידה", "איתרבאי", "והתניא", "ידה", "אין", "לי", "אלא", "ידה", "גגה", "חצירה", "וקרפיפה", "מנין", "ת\"ל", "ונתן", "מכל", "מקום"]

def words : List String := paragraph16 ++ paragraph17
abbrev ownerLiable (agentLiable choice : Bool) : Bool := !agentLiable || !choice

theorem textualCase (c : Bool) :
    ((words.drop 29).take 8 = ["כל", "היכא", "דשליח", "לאו", "בר", "חיובא", "מיחייב", "שולחו"]) ∧
    (ownerLiable false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    ((words.drop 55).take 8 = ["ידה", "אין", "לי", "אלא", "ידה", "גגה", "חצירה", "וקרפיפה"]) ∧
    (ownerLiable true true = false ∧ ownerLiable a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CourtyardAsAgentOrHand
