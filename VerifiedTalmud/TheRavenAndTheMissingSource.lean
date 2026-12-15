import VerifiedTalmud.Catalog
/-! 61a:9–10. Model the Rabbis’ reply to Rabbi Meir. The second flag means the search admits an explanation by removal. Removal can explain a missing object from the pile. The blood itself is present and still requires an origin. -/
namespace Talmud.TheRavenAndTheMissingSource
open Catalog

def paragraph9 : List String := ["הכי", "קאמר", "להו", "ר'", "מאיר", "לרבנן", "מ\"ש", "בדם", "דלא", "פליגיתו", "ומ\"ש", "בגל", "דפליגיתו"]
def paragraph10 : List String := ["ורבנן", "בשלמא", "התם", "אימא", "עורב", "נטלה", "אלא", "הכא", "האי", "דם", "מהיכא", "אתא"]

def words : List String := paragraph9 ++ paragraph10
abbrev stillUnresolved (found sourceRemoved : Bool) := !found && !sourceRemoved

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 7 = ["מ\"ש", "בדם", "דלא", "פליגיתו", "ומ\"ש", "בגל", "דפליגיתו"]) ∧
    (stillUnresolved false r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 3 = ["אימא", "עורב", "נטלה"] ∧
     (words.drop 19).take 6 = ["אלא", "הכא", "האי", "דם", "מהיכא", "אתא"]) ∧
    (stillUnresolved false true = false ∧ stillUnresolved false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRavenAndTheMissingSource
