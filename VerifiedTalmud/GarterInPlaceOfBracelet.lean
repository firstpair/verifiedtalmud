import VerifiedTalmud.Catalog
/-! 63b:7. Items: 0 bracelet, 1 garter. The garter stands in place of the bracelet but is not susceptible to impurity. -/
namespace Talmud.GarterInPlaceOfBracelet
open Catalog

def words : List String := ["ה\"ק", "בירית", "תחת", "אצעדה", "עומדת"]

abbrev impure2569 (item : Nat) : Bool := item == 0

theorem textualCase  :
    ((words.drop 0).take 1 = ["ה\"ק"]) ∧
    (impure2569 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["בירית", "תחת", "אצעדה", "עומדת"]) ∧
    (impure2569 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GarterInPlaceOfBracelet
