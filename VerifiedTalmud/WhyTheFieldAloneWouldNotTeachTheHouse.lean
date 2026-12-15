import VerifiedTalmud.Catalog
/-! 64b:8. Assume trampling damages the field and suffices to explain buyer opposition in the proposed reading. Remove trampling damage for the house. The passage tests a possible inference from teaching only the field. -/
namespace Talmud.WhyTheFieldAloneWouldNotTeachTheHouse
open Catalog

def words : List String := ["ואי", "אשמועינן", "שדה", "משום", "דקשי", "ליה", "דוושא", "אבל", "בית", "אימא", "לא"]

abbrev objects (field otherReason : Bool) := field || otherReason

theorem textualCase (r : Bool) :
    ((words.drop 0).take 7 = ["ואי", "אשמועינן", "שדה", "משום", "דקשי", "ליה", "דוושא"]) ∧
    (objects true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 7).take 4 = ["אבל", "בית", "אימא", "לא"]) ∧
    ((objects true r ≠ objects false r) ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WhyTheFieldAloneWouldNotTeachTheHouse
