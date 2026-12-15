import VerifiedTalmud.Catalog
/-! 109b:2–3. Abaye: only when it was a marker for another’s field; flags: the marker was for another, he has an excuse for writing it. He can say: had I not done so, the seller would not have sold me the other field; the flag says he has that excuse. -/
namespace Talmud.FieldMadeAMarkerForAnother
open Catalog

def paragraph2 : List String := ["עשאה", "סימן", "לאחר:", "אמר", "אביי", "לא", "שנו", "אלא", "לאחר", "אבל", "לעצמו", "לא", "איבד", "את", "זכותו"]
def paragraph3 : List String := ["דאמר", "אי", "דלא", "עבדי", "ליה", "הכי", "לא", "הוה", "מזבין", "לה", "ניהלי", "מאי", "אית", "לך", "למימר", "איבעי", "לי", "למימסר", "מודעא", "חברך", "חברא", "אית", "ליה", "וחברא", "דחברך", "חברא", "אית", "ליה"]

def words : List String := paragraph2 ++ paragraph3
abbrev lostRight (forOther hasExcuse : Bool) : Bool := forOther || !hasExcuse

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 6 = ["אמר", "אביי", "לא", "שנו", "אלא", "לאחר"]) ∧
    (lostRight true true = true ∧ lostRight false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 16).take 10 = ["אי", "דלא", "עבדי", "ליה", "הכי", "לא", "הוה", "מזבין", "לה", "ניהלי"]) ∧
    (lostRight false a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FieldMadeAMarkerForAnother
