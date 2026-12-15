import VerifiedTalmud.Catalog
/-! 25a:5–6. The first flag marks blood collected from the animal into a vessel, the second the blood of the soul that spurts at slaughter. Blood that spilled on the floor and was gathered up is disqualified. The flags are as above. The verse means blood of the soul, not blood that seeps from the skin or the final draining. -/
namespace Talmud.BloodSpilledOnTheFloor
open Catalog

def paragraph5 : List String := ["מתני׳", "נשפך", "הדם", "על", "הרצפה", "ואספו", "פסול:"]
def paragraph6 : List String := ["גמ׳", "תנו", "רבנן", "(ויקרא", "ד,", "ה)", "ולקח", "הכהן", "המשיח", "מדם", "הפר", "מדם", "הנפש", "ולא", "מדם", "העור", "ולא", "מדם", "התמצית"]

def words : List String := paragraph5 ++ paragraph6
abbrev fitBlood (collectedFromAnimal soulBlood : Bool) : Bool := collectedFromAnimal && soulBlood

theorem textualCase (s : Bool) :
    ((words.drop 1).take 6 = ["נשפך", "הדם", "על", "הרצפה", "ואספו", "פסול:"]) ∧
    (fitBlood false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x : Bool) :
    ((words.drop 18).take 8 = ["מדם", "הנפש", "ולא", "מדם", "העור", "ולא", "מדם", "התמצית"]) ∧
    (fitBlood true false = false ∧ fitBlood true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.BloodSpilledOnTheFloor
