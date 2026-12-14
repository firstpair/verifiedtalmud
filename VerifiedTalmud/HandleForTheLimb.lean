import VerifiedTalmud.Catalog
/-! 127b:16–19. The flag records whether the animal counts as a handle for the limb. Explanation 1 is the handle, explanation 2 the case of holding the small part without the large part rising with it. -/
namespace Talmud.HandleForTheLimb
open Catalog

def paragraph16 : List String := ["אמר", "רבה", "בבהמה", "נעשית", "יד", "לאבר", "קמיפלגי", "מר", "סבר", "אין", "בהמה", "נעשית", "יד", "לאבר", "ומר", "סבר", "בהמה", "נעשית", "יד", "לאבר"]
def paragraph17 : List String := ["אביי", "אמר", "באוחז", "בקטן", "ואין", "גדול", "עולה", "עמו", "קמיפלגי"]
def paragraph18 : List String := ["מר", "סבר", "אוחז", "בקטן", "ואין", "גדול", "עולה", "עמו", "הרי", "הוא", "כמוהו", "ומר", "סבר", "אינו", "כמוהו"]
def paragraph19 : List String := ["ואף", "ר'", "יוחנן", "סבר", "באוחז", "בקטן", "ואין", "גדול", "עולה", "עמו", "קא", "מיפלגי"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
def explanation (p : Person) : Nat := if p = «rabbah-b-nachmani» then 1 else 2
abbrev limbSusceptible (animalIsHandle : Bool) := animalIsHandle

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «abaye» then decide ((words.drop 20).take 1 = ["אביי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 46).take 2 = ["יוחנן", "סבר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 5 = ["בבהמה", "נעשית", "יד", "לאבר", "קמיפלגי"]) ∧
    (limbSusceptible h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 8 = ["באוחז", "בקטן", "ואין", "גדול", "עולה", "עמו", "קא", "מיפלגי"]) ∧
    (explanation «abaye» = 2 ∧ explanation «rabbi-yochanan-b-napacha» = 2 ∧ explanation «rabbah-b-nachmani» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandleForTheLimb
