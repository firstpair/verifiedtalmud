import VerifiedTalmud.Catalog
/-! 84b:15. Clear rubble. The flag says whether all left. -/
namespace Talmud.NineCutheansOneJew
open Catalog

def words : List String := ["איני", "והאמר", "ר'", "אסי", "א\"ר", "יוחנן", "תשעה", "כותיים", "וישראל", "אחד", "באותה", "חצר", "מפקחין", "בחצר", "אחרת", "אין", "מפקחין", "לא", "קשיא", "הא", "דפרוש", "כולהו", "הא", "דפרוש", "מקצתייהו"]

abbrev clear4547 (allLeft : Bool) : Bool := !allLeft

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 7 = ["תשעה", "כותיים", "וישראל", "אחד", "באותה", "חצר", "מפקחין"]) ∧
    (clear4547 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 6 = ["הא", "דפרוש", "כולהו", "הא", "דפרוש", "מקצתייהו"]) ∧
    (clear4547 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineCutheansOneJew
