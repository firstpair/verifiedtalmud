import VerifiedTalmud.Catalog
/-! 64b:1. The possibility that the agent carried out the task warrants taking account of it for stringency. The test is confined to reliance on a presumption. Independent evidence of performance is outside the case. -/
namespace Talmud.TheDirectionOfTheAgencyPresumption
open Catalog

def words : List String := ["הני", "מילי", "לחומרא", "אבל", "לקולא", "לא"]

abbrev rely614 (presumed stringent : Bool) := presumed && stringent

theorem textualCase (s : Bool) :
    ((words.drop 0).take 3 = ["הני", "מילי", "לחומרא"]) ∧
    (rely614 true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    ((words.drop 3).take 3 = ["אבל", "לקולא", "לא"]) ∧
    (rely614 p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheDirectionOfTheAgencyPresumption
