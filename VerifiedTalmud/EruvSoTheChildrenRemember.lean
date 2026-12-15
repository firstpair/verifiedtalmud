import VerifiedTalmud.Catalog
/-! 80b:8. The first flag marks that the alley is merged, the second the purpose of teaching the children. With the alley merged, only that purpose requires it. Without a merged alley the eiruv is needed anyway, whatever the reason. -/
namespace Talmud.EruvSoTheChildrenRemember
open Catalog

def words : List String := ["ולא", "אמרו", "לערב", "בחצירות", "אלא", "כדי", "שלא", "לשכח", "את", "התינוקות:"]

abbrev joinCourtyards (alleyMerged teachChildren : Bool) : Bool := !alleyMerged || teachChildren

theorem textualCase (c : Bool) :
    ((words.drop 0).take 8 = ["ולא", "אמרו", "לערב", "בחצירות", "אלא", "כדי", "שלא", "לשכח"]) ∧
    (joinCourtyards true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 5).take 3 = ["כדי", "שלא", "לשכח"]) ∧
    (joinCourtyards false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EruvSoTheChildrenRemember
