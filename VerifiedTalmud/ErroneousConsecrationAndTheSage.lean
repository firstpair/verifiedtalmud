import VerifiedTalmud.Catalog
/-! 120b:7–8. The first flag marks Beit Shammai’s view, the second a mistake. Beit Shammai say it is consecrated; Beit Hillel say it is not. The first flag marks the sage, the second annulment as opposed to release. The sage releases and the husband does not; the husband annuls and the sage does not. -/
namespace Talmud.ErroneousConsecrationAndTheSage
open Catalog

def paragraph7 : List String := ["ולב\"ש", "דאמרי", "אין", "שאלה", "בהקדש", "דתנן", "ב\"ש", "אומרים", "הקדש", "טעות", "הקדש", "וב\"ה", "אומרים", "אינו", "הקדש", "האי", "זה", "וזה", "מאי", "עבדי", "ליה"]
def paragraph8 : List String := ["זה", "הדבר", "דשחוטי", "חוץ", "מיבעי", "ליה", "על", "השוחט", "הוא", "חייב", "ואינו", "חייב", "על", "המולק", "זה", "הדבר", "דראשי", "המטות", "מיבעי", "ליה", "לחכם", "מתיר", "ואין", "בעל", "מתיר", "בעל", "מפר", "ואין", "חכם", "מפר"]

def words : List String := paragraph7 ++ paragraph8
abbrev consecrated (shammaiView mistaken : Bool) : Bool := !mistaken || shammaiView
abbrev canRelease (isSage annulment : Bool) : Bool := if annulment then !isSage else isSage

theorem textualCase  :
    ((words.drop 6).take 5 = ["ב\"ש", "אומרים", "הקדש", "טעות", "הקדש"]) ∧
    (consecrated true true = true ∧ consecrated false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 10 = ["לחכם", "מתיר", "ואין", "בעל", "מתיר", "בעל", "מפר", "ואין", "חכם", "מפר"]) ∧
    (canRelease true false = true ∧ canRelease false false = false ∧ canRelease false true = true ∧ canRelease true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ErroneousConsecrationAndTheSage
