import VerifiedTalmud.Catalog
/-! 2b:14. Assume the slaughterer touches the metal knife. The objection transmits impurity through that knife to the meat. Track only the proposed contact chain under the sword analogy. The conclusion concerns that route alone. The continuation is 3a:1. -/
namespace Talmud.SwordLikeTheSlainChallenge
open Catalog

def words : List String := ["האי", "טמא", "דאיטמא", "במאי", "אילימא", "דאיטמי", "במת", "(במדבר", "יט,", "טז)", "בחלל", "חרב", "אמר", "רחמנא"]

def context3ap1 : List String := ["חרב", "הרי", "הוא", "כחלל", "אב", "הטומאה", "הוא", "לטמייה", "לסכין", "ואזל", "סכין", "וטמיתיה", "לבשר"]
def reachesMeat (corpseImpure metalKnife touchesMeat : Bool) : Bool := corpseImpure && metalKnife && touchesMeat

theorem textualCase  :
    ((words.drop 0).take 14 = ["האי", "טמא", "דאיטמא", "במאי", "אילימא", "דאיטמי", "במת", "(במדבר", "יט,", "טז)", "בחלל", "חרב", "אמר", "רחמנא"]) ∧
    ((context3ap1.drop 0).take 13 = ["חרב", "הרי", "הוא", "כחלל", "אב", "הטומאה", "הוא", "לטמייה", "לסכין", "ואזל", "סכין", "וטמיתיה", "לבשר"] ∧ (reachesMeat true true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (corpseImpure metalKnife touchesMeat : Bool) :
    ((words.drop 0).take 14 = ["האי", "טמא", "דאיטמא", "במאי", "אילימא", "דאיטמי", "במת", "(במדבר", "יט,", "טז)", "בחלל", "חרב", "אמר", "רחמנא"]) ∧
    ((context3ap1.drop 0).take 13 = ["חרב", "הרי", "הוא", "כחלל", "אב", "הטומאה", "הוא", "לטמייה", "לסכין", "ואזל", "סכין", "וטמיתיה", "לבשר"] ∧ (reachesMeat corpseImpure metalKnife touchesMeat = true ↔ corpseImpure = true ∧ metalKnife = true ∧ touchesMeat = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases corpseImpure <;> cases metalKnife <;> cases touchesMeat <;> decide

end Talmud.SwordLikeTheSlainChallenge
