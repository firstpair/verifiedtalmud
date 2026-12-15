import VerifiedTalmud.Catalog
/-! 6b:12–13. Assume the testimony arrives before the handful is offered. Record burning first and publicly recognized non-sacred status second. Model the answer about public knowledge of the witnesses’ disqualification separately from the actual status of the offering. -/
namespace Talmud.PublicityAndTheMealOffering
open Catalog

def paragraph12 : List String := ["באו", "לה", "עדים", "שהיא", "טמאה", "מנחתה", "נשרפת", "נמצאו", "עדיה", "זוממין", "מנחתה", "חולין"]
def paragraph13 : List String := ["עדים", "זוממין", "קאמרת", "עדים", "זוממין", "קלא", "אית", "להו"]

def words : List String := paragraph12 ++ paragraph13
abbrev handling (discredited publicKnowledge : Bool) := ( !discredited, discredited && publicKnowledge )

theorem textualCase  :
    ((words.drop 0).take 7 = ["באו", "לה", "עדים", "שהיא", "טמאה", "מנחתה", "נשרפת"] ∧
     (words.drop 7).take 5 = ["נמצאו", "עדיה", "זוממין", "מנחתה", "חולין"]) ∧
    (handling false false = (true,false) ∧ handling true true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 15).take 5 = ["עדים", "זוממין", "קלא", "אית", "להו"]) ∧
    (handling d true ≠ handling d false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PublicityAndTheMealOffering
