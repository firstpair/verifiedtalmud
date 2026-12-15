import VerifiedTalmud.Catalog
/-! 23b:22. The numbers measure matza and spices; where the spices are not more than the matza, the majority is matza and it is not nullified. It is matza but called seasoned matza, which fits a majority of matza. -/
namespace Talmud.SeasonedMatzaMostlyMatza
open Catalog

def words : List String := ["הכא", "במאי", "עסקינן", "דלא", "אפיש", "לה", "תבלין", "דרובה", "מצה", "היא", "ולא", "בטלה", "דיקא", "נמי", "דקתני", "מצה", "היא", "אלא", "שנקראת", "מצה", "מתובלת", "ש\"מ"]

abbrev stillMatza (matza spice : Nat) : Bool := decide (matza ≥ spice)

theorem textualCase (m s : Nat) :
    ((words.drop 3).take 8 = ["דלא", "אפיש", "לה", "תבלין", "דרובה", "מצה", "היא", "ולא"]) ∧
    (s ≤ m → stillMatza m s = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [stillMatza]
  omega

theorem consequence  :
    ((words.drop 15).take 6 = ["מצה", "היא", "אלא", "שנקראת", "מצה", "מתובלת"]) ∧
    (stillMatza 3 1 = true ∧ stillMatza 1 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeasonedMatzaMostlyMatza
