import VerifiedTalmud.Catalog
/-! 14b:22. Place ascent between placing the frankincense and the later salting and placement on the fire. Assuming distinct steps in the stated order, the first and last must be at least three positions apart. Read the service vessel phrase with the ascent and take burning as the purpose. Holding the ascent in the vessel fixed, the two interpretations differ exactly if burning itself occurs outside the vessel. -/
namespace Talmud.CarriedInAVesselForBurning
open Catalog

def words : List String := ["ומעלהו"]
def context14bp21 : List String := ["ומלקט", "את", "לבונתה", "ונותנה", "על", "גביו", "דכתיב", "(ויקרא", "ז,", "ג)", "ואת", "כל", "הלבונה", "אשר", "על", "המנחה"]
def context15ap1 : List String := ["ומקטירו", "בכלי", "שרת", "בכלי", "שרת", "מקטיר", "ליה", "אלא", "אימא", "מעלהו", "בכלי", "שרת", "להקטירו"]
def context15ap2 : List String := ["ומולחו", "ונותנו", "על", "גבי", "האישים", "דכתיב", "(ויקרא", "ב,", "יג)", "וכל", "קרבן", "מנחתך", "במלח", "תמלח", "וגו'"]


def inVessel (raising burning : Bool) := (raising, burning)

theorem stageOrder (f r s b : Nat) :
    ((context14bp21.drop 0).take 6 = ["ומלקט", "את", "לבונתה", "ונותנה", "על", "גביו"] ∧
     (context15ap2.drop 0).take 5 = ["ומולחו", "ונותנו", "על", "גבי", "האישים"] ∧
     (words.drop 0).take 1 = ["ומעלהו"]) ∧
    (f < r → r < s → s < b → 3 ≤ b-f) := by
  refine ⟨by decide, ?_⟩
  omega

theorem attachmentOfThePhrase (b : Bool) :
    ((context15ap1.drop 0).take 3 = ["ומקטירו", "בכלי", "שרת"] ∧
     (context15ap1.drop 7).take 6 = ["אלא", "אימא", "מעלהו", "בכלי", "שרת", "להקטירו"] ∧
     (context15ap2.drop 0).take 5 = ["ומולחו", "ונותנו", "על", "גבי", "האישים"] ∧
     (words.drop 0).take 1 = ["ומעלהו"]) ∧
    (inVessel true b ≠ inVessel true true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CarriedInAVesselForBurning
