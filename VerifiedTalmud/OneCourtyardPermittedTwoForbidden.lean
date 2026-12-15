import VerifiedTalmud.Catalog
/-! 20a:2–3. A courtyard whose end opens between the well posts: may one carry from it into the area of the posts and back? Rabba said it is permitted. The first flag says the courtyard’s end enters between the posts, the second that there is only one courtyard. Rabba forbids it. One courtyard is permitted; two or more are not. -/
namespace Talmud.OneCourtyardPermittedTwoForbidden
open Catalog

def paragraph2 : List String := ["בעא", "מיניה", "אביי", "מרבה", "חצר", "שראשה", "נכנס", "לבין", "הפסין", "מהו", "לטלטל", "מתוכה", "לבין", "הפסין", "ומבין", "הפסין", "לתוכה", "א\"ל", "מותר"]
def paragraph3 : List String := ["שתים", "מאי", "אמר", "ליה", "אסור"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayCarry (courtyards : Nat) : Prop := courtyards = 1
abbrev mayCarryBetween (courtyardEnters oneCourtyard : Bool) : Bool := courtyardEnters && oneCourtyard

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["בעא", "מיניה", "אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 2 = ["מרבה", "חצר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 4).take 5 = ["חצר", "שראשה", "נכנס", "לבין", "הפסין"]) ∧
    (mayCarryBetween true true = true ∧ mayCarryBetween e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 19).take 5 = ["שתים", "מאי", "אמר", "ליה", "אסור"]) ∧
    (mayCarry 1 ∧ ¬ mayCarry (n + 2)) := by
  refine ⟨by decide, ?_⟩
  unfold mayCarry
  omega

end Talmud.OneCourtyardPermittedTwoForbidden
