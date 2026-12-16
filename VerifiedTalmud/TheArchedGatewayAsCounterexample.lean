import VerifiedTalmud.Catalog
/-! 11b:18. Use the preceding explanation of the request. An opening four handbreadths wide at height ten can qualify despite the lack of direct contact between lintel and posts. Measure width at the required level and height in handbreadths. Either shortfall defeats the dimensional premise of the comparison. -/
namespace Talmud.TheArchedGatewayAsCounterexample
open Catalog

def words : List String := ["א\"ל", "אי", "משכחת", "להו", "לא", "תימא", "להו", "לבי", "ריש", "גלותא", "ולא", "מידי", "מהא", "מתניתא", "דכיפה:"]

abbrev opening165 (width height : Nat) := 4 ≤ width ∧ 10 ≤ height
abbrev objection165 (width height : Nat) (touch : Bool) := opening165 width height ∧ touch = false

theorem textualCase  :
    ((words.drop 4).take 11 = ["לא", "תימא", "להו", "לבי", "ריש", "גלותא", "ולא", "מידי", "מהא", "מתניתא", "דכיפה:"]) ∧
    (objection165 4 10 false ∧ ¬ objection165 4 10 true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w h : Nat) :
    ((words.drop 12).take 3 = ["מהא", "מתניתא", "דכיפה:"]) ∧
    (¬ objection165 w h false ↔ w < 4 ∨ h < 10) := by
  refine ⟨by decide, ?_⟩
  simp [objection165, opening165]; omega

end Talmud.TheArchedGatewayAsCounterexample
