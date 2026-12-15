import VerifiedTalmud.Catalog
/-! 58a:4–5. The first flag marks an animal pushed by another, the second Rava’s view. Rava explains the mishna of an animal pushed by another, so its owner pays only for the benefit, and all the more so one that slipped. The other opinion is Rav Kahana’s; plain Rav Kahana is left unnamed until the catalog separates the Amoraim of that name. On that view a push is negligence, since the animals should have been led across one at a time, and the owner pays the full damage. -/
namespace Talmud.AnimalPushedIntoTheGarden
open Catalog

def paragraph4 : List String := ["היכי", "נפל", "רב", "כהנא", "אמר", "שהוחלקה", "במימי", "רגליה", "רבא", "אמר", "שדחפתה", "חברתה"]
def paragraph5 : List String := ["מ\"ד", "שדחפתה", "חברתה", "כל", "שכן", "שהוחלקה", "במימי", "רגליה", "ומאן", "דאמר", "שהוחלקה", "במימי", "רגליה", "אבל", "דחפתה", "חברתה", "פשעה", "ומשלמת", "מה", "שהזיקה", "דא\"ל", "איבעי", "לך", "עבורי", "חדא", "חדא"]

def words : List String := paragraph4 ++ paragraph5
abbrev paysOnlyBenefit (pushed followsRava : Bool) : Bool := followsRava || !pushed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 4 = ["רבא", "אמר", "שדחפתה", "חברתה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 4 = ["רבא", "אמר", "שדחפתה", "חברתה"]) ∧
    (paysOnlyBenefit p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 25).take 7 = ["אבל", "דחפתה", "חברתה", "פשעה", "ומשלמת", "מה", "שהזיקה"]) ∧
    (paysOnlyBenefit true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnimalPushedIntoTheGarden
