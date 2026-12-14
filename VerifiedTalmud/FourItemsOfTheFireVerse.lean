import VerifiedTalmud.Catalog
/-! 60a:9–10. The list follows the verse on fire. Each pair records whether fire is common there and whether the loss is great. Thorns have the first feature only and a stack the second only. -/
namespace Talmud.FourItemsOfTheFireVerse
open Catalog

def paragraph9 : List String := ["גמ׳", "אמר", "רבא", "למה", "לי", "דכתב", "רחמנא", "קוצים", "גדיש", "קמה", "ושדה"]
def paragraph10 : List String := ["צריכי", "דאי", "כתב", "רחמנא", "קוצים", "ה\"א", "קוצים", "הוא", "דחייב", "רחמנא", "משום", "דשכיח", "אש", "גבייהו", "ושכיח", "דפשע", "אבל", "גדיש", "דלא", "שכיח", "אש", "גבייהו", "ולא", "שכיח", "דפשע", "אימא", "לא", "ואי", "כתב", "רחמנא", "גדיש", "הוה", "אמינא", "גדיש", "חייב", "רחמנא", "משום", "דהפסד", "מרובה", "הוא", "אבל", "קוצים", "דהפסד", "מועט", "אימא", "לא"]

def words : List String := paragraph9 ++ paragraph10
abbrev items : List String := ["קוצים", "גדיש", "קמה", "שדה"]
abbrev thorns : Bool × Bool := (true, false)
abbrev stack : Bool × Bool := (false, true)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["קוצים", "גדיש", "קמה", "ושדה"]) ∧
    (items.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 21).take 4 = ["משום", "דשכיח", "אש", "גבייהו"] ∧
     (words.drop 47).take 4 = ["משום", "דהפסד", "מרובה", "הוא"]) ∧
    (thorns ≠ stack ∧ thorns.1 = true ∧ thorns.2 = false ∧ stack.1 = false ∧ stack.2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourItemsOfTheFireVerse
