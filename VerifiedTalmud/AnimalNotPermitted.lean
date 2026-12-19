import VerifiedTalmud.Catalog
/-! 23b:5. Animal. Not permitted. -/
namespace Talmud.AnimalNotPermitted
open Catalog

def words : List String := ["ואידך", "בבהמה", "קאמרינן", "בבהמה", "מיהת", "לא", "אישתרי"]

abbrev permitted4217 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["ואידך"]) ∧
    (permitted4217 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["בבהמה", "מיהת", "לא", "אישתרי"]) ∧
    (permitted4217 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnimalNotPermitted
