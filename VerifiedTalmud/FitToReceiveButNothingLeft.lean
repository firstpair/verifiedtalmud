import VerifiedTalmud.Catalog
/-! 141a:1. The first flag marks one fit to receive, the second that the estate has anything for him. For Abaye the tumtum is fit but gets nothing. Fit to inherit but having nothing, and likewise fit to be sustained but having nothing: being fit is not enough without property. -/
namespace Talmud.FitToReceiveButNothingLeft
open Catalog

def words : List String := ["אלא", "לאביי", "מאי", "ניזון", "כבת", "ולטעמיך", "לרבא", "מאי", "יורש", "כבן", "אלא", "ראוי", "לירש", "ואין", "לו", "ה\"נ", "ראוי", "לזון", "ואין", "לו:"]

abbrev receives (fitToReceive estateHasAny : Bool) : Bool := fitToReceive && estateHasAny

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אלא", "לאביי", "מאי"]) else
  if p = «rava» then decide ((words.drop 6).take 3 = ["לרבא", "מאי", "יורש"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אלא", "לאביי", "מאי", "ניזון", "כבת"]) ∧
    (receives true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 5 = ["אלא", "ראוי", "לירש", "ואין", "לו"]) ∧
    (receives f false = false ∧ (receives f e = true ↔ f = true ∧ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases e <;> decide

end Talmud.FitToReceiveButNothingLeft
