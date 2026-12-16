import VerifiedTalmud.Catalog
/-! 43a:11. For an otherwise qualifying undedicated house, the shorter expression covers personal construction. The expanded reading admits purchase, inheritance and gift as alternative modes of acquisition. -/
namespace Talmud.AcquiringTheNewHouseWithoutBuilding
open Catalog

def words : List String := ["מי", "האיש", "אשר", "בנה", "בית", "חדש", "כו'", "תנו", "רבנן", "אשר", "בנה", "אין", "לי", "אלא", "אשר", "בנה", "לקח", "וירש", "וניתן", "לו", "במתנה", "מנין", "ת\"ל", "מי", "האיש", "אשר", "בנה"]

abbrev house482 (broad built bought inherited gift : Bool) := built || (broad && (bought || inherited || gift))

theorem textualCase (b p i g : Bool) :
    ((words.drop 9).take 7 = ["אשר", "בנה", "אין", "לי", "אלא", "אשר", "בנה"]) ∧
    (house482 false b p i g = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> cases i <;> cases g <;> decide

theorem consequence (p i g : Bool) :
    ((words.drop 16).take 11 = ["לקח", "וירש", "וניתן", "לו", "במתנה", "מנין", "ת\"ל", "מי", "האיש", "אשר", "בנה"]) ∧
    (house482 true false p i g = true ↔ p = true ∨ i = true ∨ g = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> cases g <;> decide

end Talmud.AcquiringTheNewHouseWithoutBuilding
