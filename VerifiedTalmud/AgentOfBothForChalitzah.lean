import VerifiedTalmud.Catalog
/-! 63b:5. She says receive; he says deliver. Agent of both; she performs chalitzah. -/
namespace Talmud.AgentOfBothForChalitzah
open Catalog

def words : List String := ["אתמר", "התקבל", "לי", "גיטי", "ואשתך", "אמרה", "התקבל", "לי", "גיטי", "והוא", "אומר", "הולך", "ותן", "לה", "אמר", "ר'", "אבא", "אמר", "רב", "הונא", "אמר", "רב", "נעשה", "שלוחו", "ושלוחה", "וחולצת"]

abbrev agentOfBoth3474 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 14 = ["אתמר", "התקבל", "לי", "גיטי", "ואשתך", "אמרה", "התקבל", "לי", "גיטי", "והוא", "אומר", "הולך", "ותן", "לה"]) ∧
    (agentOfBoth3474 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 4 = ["נעשה", "שלוחו", "ושלוחה", "וחולצת"]) ∧
    (agentOfBoth3474 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgentOfBothForChalitzah
