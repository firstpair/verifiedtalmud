import VerifiedTalmud.Catalog
/-! 90b:8–9. Give each a rank by one criterion: the bird sin offering beats the animal burnt offering, the burnt offering beats the tithe, and the tithe beats the bird. No single numeric rank can satisfy all three. There the animal tithe, a slaughtered offering, is preferred; in the West they reason through the burnt offering instead. With ranks 3, 2, 1 for tithe, burnt offering and bird, the tithe comes first. -/
namespace Talmud.BirdSinOfferingBurntOfferingAndTithe
open Catalog

def paragraph8 : List String := ["איבעיא", "להו", "חטאת", "העוף", "ועולת", "בהמה", "ומעשר", "איזו", "מהן", "קודם", "תיקדום", "חטאת", "העוף", "איכא", "מעשר", "דקדים", "לה", "ליקדים", "מעשר", "איכא", "עולת", "בהמה", "דקדמה", "ליה", "תיקדום", "עולת", "בהמה", "איכא", "חטאת", "העוף", "דקדמה", "לה"]
def paragraph9 : List String := ["הכא", "תרגימו", "מין", "זבח", "עדיף", "במערבא", "אמרי", "עיילא", "בה", "עולת", "בהמה", "בחטאת", "העוף", "ואגבהתה", "ממעשר:"]

def words : List String := paragraph8 ++ paragraph9
abbrev beats (a b : Nat) : Bool := decide (a > b)

theorem textualCase (a b c : Nat) :
    ((words.drop 7).take 3 = ["איזו", "מהן", "קודם"]) ∧
    (¬ (a > b ∧ b > c ∧ c > a)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    ((words.drop 34).take 3 = ["מין", "זבח", "עדיף"]) ∧
    (beats 3 2 = true ∧ beats 3 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdSinOfferingBurntOfferingAndTithe
