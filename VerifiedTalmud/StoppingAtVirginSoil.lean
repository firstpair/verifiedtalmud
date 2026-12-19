import VerifiedTalmud.Catalog
/-! 61a:6. Assume the search has revealed no source of impurity. The Sages accept bedrock as a stopping point. Virgin soil is an alternative endpoint. Until one of the two is reached there is no stopping ground under this rule. -/
namespace Talmud.StoppingAtVirginSoil
open Catalog

def words : List String := ["וחכמים", "אומרים", "בודק", "עד", "שמגיע", "לסלע", "או", "לבתולה"]

def stop (bedrock virginSoil : Bool) : Bool := bedrock || virginSoil

theorem textualCase  :
    ((words.drop 2).take 4 = ["בודק", "עד", "שמגיע", "לסלע"]) ∧
    (stop true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (bedrock virginSoil : Bool) :
    ((words.drop 5).take 3 = ["לסלע", "או", "לבתולה"]) ∧
    (stop bedrock virginSoil = false ↔ bedrock = false ∧ virginSoil = false) := by
  refine ⟨by decide, ?_⟩
  cases bedrock <;> cases virginSoil <;> decide

end Talmud.StoppingAtVirginSoil
