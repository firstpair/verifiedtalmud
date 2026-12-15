import VerifiedTalmud.Catalog
/-! 46b:5. The flags mark that the alley joining already covers the courtyards and that the aim is to keep the law of eruv alive among children. They make it only for that reason. The flags mark that it is a Torah requirement and that it is for the children’s sake. The reason is educational, not a requirement of law. -/
namespace Talmud.EruvSoChildrenRemember
open Catalog

def words : List String := ["ולא", "אמרו", "לערב", "חצירות", "אלא", "כדי", "שלא", "לשכח", "תורת", "עירוב", "מן", "התינוקות"]

abbrev courtyardEruv (alleyMerged remindChildren : Bool) : Bool := !alleyMerged || remindChildren
abbrev forTeaching (torahRequirement forChildren : Bool) : Bool := !torahRequirement && forChildren

theorem textualCase (r : Bool) :
    ((words.drop 0).take 4 = ["ולא", "אמרו", "לערב", "חצירות"]) ∧
    (courtyardEruv true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t c : Bool) :
    ((words.drop 6).take 6 = ["שלא", "לשכח", "תורת", "עירוב", "מן", "התינוקות"]) ∧
    (forTeaching t c = true ↔ t = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

end Talmud.EruvSoChildrenRemember
