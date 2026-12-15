import VerifiedTalmud.Catalog
/-! 84b:6–7. The first flag says the payment is monetary, not a fine; the second that the case is common. Babylonian judges act as agents of the ordained judges of Eretz Yisrael only for monetary payments, so double payment, a fine, is not collected. Injury of a person by a person is monetary but uncommon, so it too is not collected. Only common monetary cases are. -/
namespace Talmud.BabylonianJudgesAsAgents
open Catalog

def paragraph6 : List String := ["אמרי", "כי", "קא", "עבדינן", "שליחותייהו", "בממונא", "בקנסא", "לא", "עבדינן", "שליחותייהו"]
def paragraph7 : List String := ["אדם", "באדם", "דממונא", "הוא", "נעבד", "שליחותייהו", "כי", "קא", "עבדינן", "שליחותייהו", "במילתא", "דשכיחא", "אדם", "באדם", "דלא", "שכיחא", "לא", "עבדינן", "שליחותייהו"]

def words : List String := paragraph6 ++ paragraph7
abbrev agentFor (monetary common : Bool) : Bool := monetary && common

theorem textualCase  :
    ((words.drop 1).take 9 = ["כי", "קא", "עבדינן", "שליחותייהו", "בממונא", "בקנסא", "לא", "עבדינן", "שליחותייהו"]) ∧
    (agentFor false true = false ∧ agentFor true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m c : Bool) :
    ((words.drop 22).take 7 = ["אדם", "באדם", "דלא", "שכיחא", "לא", "עבדינן", "שליחותייהו"]) ∧
    (agentFor m c = true ↔ m = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.BabylonianJudgesAsAgents
