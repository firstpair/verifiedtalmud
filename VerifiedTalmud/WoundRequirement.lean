import VerifiedTalmud.Catalog
/-! 84b:8–9. The flag marks a wound. The verse sets striking a person beside striking an animal. One who weakens an animal with stones is liable. The objection is that the comparison would wrongly exempt him. -/
namespace Talmud.WoundRequirement
open Catalog

def paragraph8 : List String := ["אמר", "קרא", "(ויקרא", "כד,", "כא)", "מכה", "אדם", "ומכה", "בהמה", "מה", "מכה", "בהמה", "עד", "דעביד", "בה", "חבורה", "דכתיב", "בה", "נפש", "אף", "מכה", "אדם", "עד", "דעביד", "חבורה"]
def paragraph9 : List String := ["מתקיף", "לה", "רב", "ירמיה", "אלא", "מעתה", "הכחישה", "באבנים", "הכי", "נמי", "דלא", "מיחייב", "אלא", "אם", "אינו", "ענין", "לנפש", "בהמה", "דהא", "אי", "נמי", "הכחישה", "באבנים", "חייב", "תניהו", "ענין", "לנפש", "אדם"]

def words : List String := paragraph8 ++ paragraph9
abbrev manLiable (wound : Bool) := wound
abbrev beastLiable (wound weakened : Bool) := wound || weakened

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 28).take 1 = ["ירמיה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 19).take 6 = ["אף", "מכה", "אדם", "עד", "דעביד", "חבורה"]) ∧
    (manLiable w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 31).take 6 = ["הכחישה", "באבנים", "הכי", "נמי", "דלא", "מיחייב"]) ∧
    (beastLiable false k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.WoundRequirement
