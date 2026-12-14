import VerifiedTalmud.Catalog
/-! 51b:8. The flags mark a year of famine and the poor. Rabbi Yehuda relates that they gave to the poor in years of famine. The flags mark being at the boundary at nightfall and being a pauper on the road. Dark found them at the boundary, and in the morning they came in. -/
namespace Talmud.FigsForPaupersAtTheBoundary
open Catalog

def words : List String := ["א\"ר", "יהודה", "מעשה", "באנשי", "בית", "ממל", "ובאנשי", "בית", "גוריון", "בארומא", "שהיו", "מחלקין", "גרוגרות", "וצימוקין", "לעניים", "בשני", "בצורת", "ובאין", "עניי", "כפר", "שיחין", "ועניי", "כפר", "חנניה", "ומחשיכין", "על", "התחום", "למחרת", "משכימין", "ובאין"]

abbrev distributed (famine poor : Bool) := famine && poor
abbrev mayEnter (atBoundaryAtDark pauper : Bool) := atBoundaryAtDark && pauper

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["יהודה", "מעשה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 7 = ["שהיו", "מחלקין", "גרוגרות", "וצימוקין", "לעניים", "בשני", "בצורת"]) ∧
    (distributed true true = true ∧ distributed false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 6 = ["ומחשיכין", "על", "התחום", "למחרת", "משכימין", "ובאין"]) ∧
    (mayEnter true true = true ∧ mayEnter false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FigsForPaupersAtTheBoundary
