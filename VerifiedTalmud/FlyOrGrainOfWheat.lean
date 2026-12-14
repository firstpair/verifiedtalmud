import VerifiedTalmud.Catalog
/-! 61a:26–27. The flags are carrying a load, another entrance, riding a donkey and wearing tefillin. 1 is a fly and 2 a grain of wheat. -/
namespace Talmud.FlyOrGrainOfWheat
open Catalog

def paragraph26 : List String := ["ולא", "אמרן", "אלא", "דלא", "דרי", "מידי", "ואי", "דרי", "מידי", "לית", "לן", "בה", "ולא", "אמרן", "אלא", "דליכא", "פתחא", "אחרינא", "ואי", "איכא", "פתחא", "אחרינא", "לית", "לן", "בה", "ולא", "אמרן", "אלא", "דלא", "רכיב", "חמרא", "אבל", "רכיב", "חמרא", "לית", "לן", "בה", "ולא", "אמרן", "אלא", "דלא", "מנח", "תפילין", "אבל", "מנח", "תפילין", "לית", "לן", "בה:"]
def paragraph27 : List String := ["אמר", "רב", "יצר", "הרע", "דומה", "לזבוב", "ויושב", "בין", "שני", "מפתחי", "הלב", "שנא'", "(קהלת", "י,", "א)", "זבובי", "מות", "יבאיש", "יביע", "שמן", "רוקח", "ושמואל", "אמר", "כמין", "חטה", "הוא", "דומה", "שנאמר", "(בראשית", "ד,", "ז)", "לפתח", "חטאת", "רובץ"]

def words : List String := paragraph26 ++ paragraph27
abbrev objectionable (carrying otherDoor riding tefillin : Bool) := !(carrying || otherDoor || riding || tefillin)
abbrev image (shmuel : Bool) : Nat := if shmuel then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 49).take 3 = ["אמר", "רב", "יצר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 70).take 1 = ["ושמואל"]) else
  false

theorem textualCase (c d r t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 25).take 6 = ["ולא", "אמרן", "אלא", "דלא", "רכיב", "חמרא"]) ∧
    (objectionable c d r t = true ↔ (c = false ∧ d = false ∧ r = false ∧ t = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> cases r <;> cases t <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 72).take 4 = ["כמין", "חטה", "הוא", "דומה"]) ∧
    (image false = 1 ∧ image true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlyOrGrainOfWheat
