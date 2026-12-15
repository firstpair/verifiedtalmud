import VerifiedTalmud.Catalog
/-! 14b:15. The flags mark a king and a minister. Kings will rise and ministers will bow. Not all rise and not all bow: a king rises, whatever else is true of him. Rabbi Elazar is the Amora Rabbi Elazar ben Pedat. -/
namespace Talmud.KingsRiseMinistersBow
open Catalog

def words : List String := ["ואמר", "ר'", "אלעזר", "לא", "הכל", "בקימה", "ולא", "הכל", "בהשתחויה", "מלכים", "בקימה", "ושרים", "בהשתחויה", "מלכים", "בקימה", "דכתיב", "(ישעיהו", "מט,", "ז)", "כה", "אמר", "ה'", "גואל", "ישראל", "קדושו"]

abbrev bows (isKing isMinister : Bool) : Bool := !isKing && isMinister

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 9).take 4 = ["מלכים", "בקימה", "ושרים", "בהשתחויה"]) ∧
    (bows true false = false ∧ bows false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 6 = ["לא", "הכל", "בקימה", "ולא", "הכל", "בהשתחויה"]) ∧
    (bows true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.KingsRiseMinistersBow
