import VerifiedTalmud.Catalog
/-! 32a:5–7. The time to slaughter another animal. Times are in arbitrary equal units. Rav Kahana, who asks with Rav Asi, is not named, following the project’s rule for plain Rav Kahana; Rav Asi is the student of Rav (Rav Assi I). If a bird is measured by the time for a bird, a pause invalidates sooner than if it is measured by the time for an animal, since a bird is slaughtered faster. -/
namespace Talmud.PauseOfAnotherSlaughter
open Catalog

def paragraph5 : List String := ["גמ׳", "מאי", "כדי", "שחיטה", "אמר", "רב", "כדי", "שחיטת", "בהמה", "אחרת"]
def paragraph6 : List String := ["אמרי", "ליה", "רב", "כהנא", "ורב", "אסי", "לרב", "כדי", "שחיטת", "בהמה", "לבהמה", "ועוף", "לעוף", "או", "דלמא", "אף", "בהמה", "לעוף"]
def paragraph7 : List String := ["אמר", "להו", "לא", "הוה", "בדיחנא", "ביה", "בחביבי", "דאישייליה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev invalidPause (pause slaughterTime : Nat) : Bool := decide (pause ≥ slaughterTime)
abbrev bound (sameKindOnly bird : Bool) (animalTime birdTime : Nat) : Nat := if bird && sameKindOnly then birdTime else animalTime

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 2 = ["אמר", "רב"]) else
  if p = «rav-assi» then decide ((words.drop 14).take 2 = ["ורב", "אסי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 6).take 4 = ["כדי", "שחיטת", "בהמה", "אחרת"]) ∧
    (invalidPause 3 2 = true ∧ invalidPause 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 23).take 5 = ["או", "דלמא", "אף", "בהמה", "לעוף"]) ∧
    (b < a → bound true true a b < bound false true a b) := by
  refine ⟨by decide, ?_⟩
  intro h; exact h

end Talmud.PauseOfAnotherSlaughter
