import VerifiedTalmud.Catalog
/-! 15a:1–3. Step 0 is bringing it up to the altar, 1 burning it. He brings it up in a service vessel in order to burn it; he does not burn it in the vessel. After the handful is offered the remainders are eaten by Aaron and his sons. The flag marks that the handful was offered. -/
namespace Talmud.HandfulSaltedRemaindersEaten
open Catalog

def paragraph1 : List String := ["ומקטירו", "בכלי", "שרת", "בכלי", "שרת", "מקטיר", "ליה", "אלא", "אימא", "מעלהו", "בכלי", "שרת", "להקטירו"]
def paragraph2 : List String := ["ומולחו", "ונותנו", "על", "גבי", "האישים", "דכתיב", "(ויקרא", "ב,", "יג)", "וכל", "קרבן", "מנחתך", "במלח", "תמלח", "וגו'"]
def paragraph3 : List String := ["קרב", "הקומץ", "שיריה", "נאכלין", "מנלן", "דכתיב", "(ויקרא", "ב,", "ב)", "והקטיר", "הכהן", "את", "אזכרתה", "וגו'", "וכתיב", "(ויקרא", "ב,", "ג)", "והנותרת", "מן", "המנחה", "לאהרן", "ולבניו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev inVessel (step : Nat) : Bool := step == 0
abbrev remainderTo (p : Person) (handfulOffered : Bool) : Bool := if p = «aaron» then handfulOffered else false

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 49).take 2 = ["לאהרן", "ולבניו"]) else
  false

theorem textualCase  :
    (inPassage «aaron» = true ∧
     (words.drop 9).take 4 = ["מעלהו", "בכלי", "שרת", "להקטירו"]) ∧
    (inVessel 0 = true ∧ inVessel 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 46).take 5 = ["והנותרת", "מן", "המנחה", "לאהרן", "ולבניו"]) ∧
    (remainderTo «aaron» h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HandfulSaltedRemaindersEaten
