import VerifiedTalmud.Catalog
/-! 74b:10. The flags mark that he was appointed as agent and that he is a merchant who buys and sells. Derive it from his having been made an agent at the outset. It speaks of a merchant who buys and sells for himself, so the agency argument does not apply. -/
namespace Talmud.AgentWhoTradesForHimself
open Catalog

def words : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "ותיפוק", "ליה", "דשליח", "שוייה", "מעיקרא", "א\"ל", "בתגרא", "דזבין", "ומזבין:"]

abbrev agentBound (appointedAgent merchant : Bool) : Bool := appointedAgent && !merchant

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 2).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 6).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 8).take 5 = ["ותיפוק", "ליה", "דשליח", "שוייה", "מעיקרא"]) ∧
    (agentBound true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 14).take 2 = ["בתגרא", "דזבין"]) ∧
    (agentBound true true = false ∧ agentBound false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AgentWhoTradesForHimself
