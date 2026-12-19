import VerifiedTalmud.Catalog
/-! 86b:4. Capital. None. -/
namespace Talmud.NoLashesForCapitalWarning
open Catalog

def words : List String := ["דאי", "ר'", "יוחנן", "כיון", "דאמר", "נהרגין", "הוה", "ליה", "לאו", "שניתן", "לאזהרת", "מיתת", "ב\"ד", "וכל", "לאו", "שניתן", "לאזהרת", "מיתת", "ב\"ד", "אין", "לוקין", "עליו", "איהו", "לא", "לקי", "אינהו", "היכי", "לקו"]

abbrev lashes5373 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 7 = ["הוה", "ליה", "לאו", "שניתן", "לאזהרת", "מיתת", "ב\"ד"]) ∧
    (lashes5373 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 9 = ["וכל", "לאו", "שניתן", "לאזהרת", "מיתת", "ב\"ד", "אין", "לוקין", "עליו"]) ∧
    (lashes5373 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoLashesForCapitalWarning
