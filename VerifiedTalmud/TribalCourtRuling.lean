import VerifiedTalmud.Catalog
/-! 5a:3. A true flag marks the tribe that acted on its own court’s ruling. A false flag marks a ruling that did not come from the Great Court. -/
namespace Talmud.TribalCourtRuling
open Catalog

def words : List String := ["הורו", "ב\"ד", "של", "אחד", "מן", "השבטים", "ועשה", "אותו", "השבט", "על", "פיהן", "אותו", "שבט", "הוא", "חייב", "ושאר", "כל", "השבטים", "פטורין", "דברי", "רבי", "יהודה", "וחכמים", "אומרים", "אין", "חייבין", "אלא", "על", "הוריות", "בית", "דין", "הגדול", "בלבד", "שנאמר", "(ויקרא", "ד,", "יג)", "ואם", "כל", "עדת", "ישראל", "ישגו", "ולא", "עדת", "אותו", "שבט:"]

abbrev yehudaLiable (acted : Bool) := acted
abbrev sagesLiable (greatCourt : Bool) := greatCourt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 1 = ["יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 8 = ["אותו", "שבט", "הוא", "חייב", "ושאר", "כל", "השבטים", "פטורין"]) ∧
    (yehudaLiable a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 9 = ["אין", "חייבין", "אלא", "על", "הוריות", "בית", "דין", "הגדול", "בלבד"]) ∧
    (sagesLiable false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TribalCourtRuling
