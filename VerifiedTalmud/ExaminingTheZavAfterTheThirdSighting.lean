import VerifiedTalmud.Catalog
/-! 37a:5–7. The mishna examines him after the first and second sightings but not the third. The flag marks Rabbi Eliezer’s view, the number the sighting. Rabbi Eliezer examines even after the third, but not after the fourth. -/
namespace Talmud.ExaminingTheZavAfterTheThirdSighting
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "לאיי", "האי", "נמי", "גורם", "הוא", "דתנן", "ראה", "ראייה", "ראשונה", "בודקין", "אותו", "שניה", "בודקין", "אותו", "שלישית", "אין", "בודקין", "אותו"]
def paragraph6 : List String := ["ולרבי", "אליעזר", "דאמר", "אף", "בשלישי'", "בודקין", "אותו", "ה\"נ", "כיון", "דלא", "גרים", "לא", "סתר", "אמר", "ליה", "לרבי", "אליעזר", "ה\"נ"]
def paragraph7 : List String := ["ת\"ש", "רבי", "אליעזר", "אומר", "אף", "בשלישית", "בודקין", "אותו", "ברביעית", "אין", "בודקין", "אותו", "מאי", "לאו", "לסתירה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev examined (eliezer : Bool) (sighting : Nat) : Bool := decide (sighting ≤ 2) || (eliezer && decide (sighting = 3))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 38).take 4 = ["ת\"ש", "רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 4 = ["שלישית", "אין", "בודקין", "אותו"]) ∧
    (examined false 2 = true ∧ examined false 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 46).take 4 = ["ברביעית", "אין", "בודקין", "אותו"]) ∧
    (examined true 3 = true ∧ examined true 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExaminingTheZavAfterTheThirdSighting
