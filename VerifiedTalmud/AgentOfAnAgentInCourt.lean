import VerifiedTalmud.Catalog
/-! 29b:5–6. The flags mark an agent appointing a further agent and doing so in court. The question is only whether the second condition is needed. The last agent says “I am the agent of the court,” so an agent may appoint another, but only in court. -/
namespace Talmud.AgentOfAnAgentInCourt
open Catalog

def paragraph5 : List String := ["רב", "נחמן", "בר", "יצחק", "מתני", "הכי", "אמרו", "ליה", "רבנן", "לאבימי", "בריה", "דר'", "אבהו", "בעי", "מיניה", "מר'", "אבהו", "שליח", "דשליח", "כי", "משוי", "שליח", "בב\"ד", "או", "שלא", "בב\"ד"]
def paragraph6 : List String := ["אמר", "להו", "ותיבעי", "לכו", "אי", "משוי", "שליח", "בעלמא", "אמרו", "ליה", "הא", "לא", "קא", "מיבעיא", "לן", "דתנן", "אין", "השליח", "האחרון", "מכלל", "דשליח", "משוי", "שליח", "אלא", "כי", "קא", "מיבעיא", "לן", "בב\"ד", "או", "שלא", "בבית", "דין", "אמר", "להו", "הא", "נמי", "לא", "תיבעי", "לכו", "דקתני", "אלא", "אומר", "שליח", "ב\"ד", "אני"]

def words : List String := paragraph5 ++ paragraph6
abbrev validChain (agentAppoints inCourt : Bool) : Bool := agentAppoints && inCourt

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 5 = ["רב", "נחמן", "בר", "יצחק", "מתני"]) else
  if p = «avimi-b-abbahu» then decide ((words.drop 9).take 2 = ["לאבימי", "בריה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 16).take 3 = ["אבהו", "שליח", "דשליח"]) else
  false

theorem textualCase (a c : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «avimi-b-abbahu» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 17).take 5 = ["שליח", "דשליח", "כי", "משוי", "שליח"]) ∧
    (validChain a c = true ↔ a = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «avimi-b-abbahu» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 67).take 3 = ["אלא", "אומר", "שליח"]) ∧
    (validChain a false = false ∧ validChain true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AgentOfAnAgentInCourt
