import VerifiedTalmud.Catalog
/-! 126b:7–8. The first flag says the flesh is covered by a protective layer; the second that the layer has openings through which the flesh can be touched. An animal in its hide has many openings. The kidney is covered, and the sinews drawn out of it provide the opening; without them a covered kidney would not impart impurity. -/
namespace Talmud.AnimalInItsHideAndTheKidney
open Catalog

def paragraph7 : List String := ["א\"ל", "רבי", "זירא", "לאביי", "אלא", "מעתה", "בהמה", "בעורה", "לא", "תטמא", "פוק", "חזי", "כמה", "נקבים", "יש", "בה"]
def paragraph8 : List String := ["א\"ל", "רב", "פפא", "לרבא", "אלא", "מעתה", "כוליא", "בחלבה", "לא", "תטמא", "תא", "חזי", "כמה", "חוטין", "נמשכין", "הימנה"]

def words : List String := paragraph7 ++ paragraph8
abbrev imparts (coveredLayer hasOpenings : Bool) : Bool := !coveredLayer || hasOpenings

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["א\"ל", "רבי", "זירא"]) else
  if p = «abaye» then decide ((words.drop 3).take 2 = ["לאביי", "אלא"]) else
  if p = «rav-pappa» then decide ((words.drop 16).take 3 = ["א\"ל", "רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 19).take 2 = ["לרבא", "אלא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 12 = ["אלא", "מעתה", "בהמה", "בעורה", "לא", "תטמא", "פוק", "חזי", "כמה", "נקבים", "יש", "בה"]) ∧
    (imparts c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 10 = ["כוליא", "בחלבה", "לא", "תטמא", "תא", "חזי", "כמה", "חוטין", "נמשכין", "הימנה"]) ∧
    (imparts true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AnimalInItsHideAndTheKidney
