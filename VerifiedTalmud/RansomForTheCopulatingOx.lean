import VerifiedTalmud.Catalog
/-! 40b:23–25. The flags mark that it gored, that it copulated, and that the victim died. A death caused by the horn or by copulation makes no difference: what matters is that the animal killed. The flags mark that the animal killed the victim and that the court put the animal to death. Abaye places the case where the animal copulated without killing and the court executed it: one might think ransom is owed, but ransom depends on the animal having killed. -/
namespace Talmud.RansomForTheCopulatingOx
open Catalog

def paragraph23 : List String := ["אמר", "מר", "נוגח", "משלם", "את", "הכופר", "רובע", "אינו", "משלם", "את", "הכופר", "ה\"ד", "אילימא", "דרבעה", "וקטלה", "מה", "לי", "קטלה", "בקרנא", "מה", "לי", "קטלה", "ברביעה"]
def paragraph24 : List String := ["ואלא", "דרבעה", "ולא", "קטלה", "האי", "דלא", "משלם", "כופר", "משום", "דלא", "קטלה", "הוא"]
def paragraph25 : List String := ["אמר", "אביי", "לעולם", "דרבעה", "ולא", "קטלה", "דאתיוה", "לבי", "דינא", "וקטלוה", "מהו", "דתימא"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
abbrev ransomDue (gored copulated killed : Bool) : Bool := (gored || copulated) && killed
abbrev ownerPaysRansom (animalKilledVictim courtKilledAnimal : Bool) : Bool := animalKilledVictim || (courtKilledAnimal && animalKilledVictim)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 36).take 1 = ["אביי"]) else
  false

theorem textualCase (g r k : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 15).take 8 = ["מה", "לי", "קטלה", "בקרנא", "מה", "לי", "קטלה", "ברביעה"]) ∧
    (ransomDue g r k = true ↔ (g = true ∨ r = true) ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> cases k <;> decide

theorem consequence (k c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 37).take 8 = ["לעולם", "דרבעה", "ולא", "קטלה", "דאתיוה", "לבי", "דינא", "וקטלוה"]) ∧
    (ownerPaysRansom k c = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases c <;> decide

end Talmud.RansomForTheCopulatingOx
