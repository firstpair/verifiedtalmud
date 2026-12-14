import VerifiedTalmud.Catalog
/-! 11b:18. Status 0: no benefit and no misuse; 1: misuse applies. Items: 0 ashes after removal, 1 ashes consecrated from the start, 2 doves whose time has not come, 3 pigeons past their time. The paragraph names no one. The flags mark consecrating the ashes from the start, and ashes after their removal (already used for their mitzva); misuse applies only to the first. -/
namespace Talmud.AshesOfTheInnerAltarAndTheMenorah
open Catalog

def words : List String := ["מתני׳", "דישון", "מזבח", "הפנימי", "והמנורה", "לא", "נהנין", "ולא", "מועלין", "המקדיש", "דישון", "בתחלה", "מועלין", "בה", "תורין", "שלא", "הגיע", "זמנן", "ובני", "יונה", "שעבר", "זמנן", "לא", "נהנין", "ולא", "מועלין"]

abbrev status (item : Nat) : Nat := if item == 1 then 1 else 0
abbrev sacrilege (consecratedAtStart afterRemoval : Bool) : Bool := consecratedAtStart && !afterRemoval

theorem textualCase  :
    ((words.drop 1).take 8 = ["דישון", "מזבח", "הפנימי", "והמנורה", "לא", "נהנין", "ולא", "מועלין"]) ∧
    (status 0 = 0 ∧ status 1 = 1 ∧ status 2 = 0 ∧ status 3 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c a : Bool) :
    ((words.drop 9).take 5 = ["המקדיש", "דישון", "בתחלה", "מועלין", "בה"]) ∧
    (sacrilege c a = true ↔ (c = true ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.AshesOfTheInnerAltarAndTheMenorah
