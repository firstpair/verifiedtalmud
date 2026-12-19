import VerifiedTalmud.Catalog
/-! 78a:2. Not acquired. Unresolved. -/
namespace Talmud.SoldHigherUnresolved
open Catalog

def words : List String := ["פשיטא", "בעי", "לזבוני", "במאה", "ולא", "אשכח", "וזבין", "במאתים", "וקא", "עייל", "ונפיק", "אזוזי", "לא", "קני", "אלא", "אי", "בעי", "לזבוני", "במאה", "ולא", "אשכח", "ואי", "טרח", "הוה", "משכח", "ולא", "טרח", "וזבין", "במאתים", "וקא", "עייל", "ונפיק", "אזוזי", "מאי", "כמוכר", "שדהו", "מפני", "רעתה", "דמי", "או", "לא", "תיקו"]

abbrev resolved4821 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 7 = ["בעי", "לזבוני", "במאה", "ולא", "אשכח", "וזבין", "במאתים"]) ∧
    (resolved4821 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 8 = ["כמוכר", "שדהו", "מפני", "רעתה", "דמי", "או", "לא", "תיקו"]) ∧
    (resolved4821 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoldHigherUnresolved
