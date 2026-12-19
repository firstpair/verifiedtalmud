import VerifiedTalmud.Catalog
/-! 29a:29. The reconstruction in 29a:30 excepts the inciter from the general treatment of a missing defense in capital cases. Within this procedural comparison, the ordinary capital case is distinguished from the civil example and the inciter. -/
namespace Talmud.InciterDefenseException
open Catalog

def words : List String := ["ואין", "טוענין", "למסית"]

def context29ap30 : List String := ["מסית", "מאן", "דכר", "שמיה", "חסורי", "מיחסרא", "והכי", "קתני", "אם", "לא", "טען", "אין", "טוענין", "לו", "ובדיני", "נפשות", "אע\"ג", "דלא", "טען", "טוענין", "לו", "ואין", "טוענין", "למסית"]
def suppliesDefense (capital incitement : Bool) := capital && !incitement

theorem textualCase  :
    ((words.drop 0).take 3 = ["ואין", "טוענין", "למסית"]) ∧
    ((context29ap30.drop 14).take 10 = ["ובדיני", "נפשות", "אע\"ג", "דלא", "טען", "טוענין", "לו", "ואין", "טוענין", "למסית"] ∧ (suppliesDefense true true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c i : Bool) :
    ((words.drop 0).take 3 = ["ואין", "טוענין", "למסית"]) ∧
    ((context29ap30.drop 14).take 10 = ["ובדיני", "נפשות", "אע\"ג", "דלא", "טען", "טוענין", "לו", "ואין", "טוענין", "למסית"] ∧ (suppliesDefense c i = true ↔ c = true ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

end Talmud.InciterDefenseException
