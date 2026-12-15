import VerifiedTalmud.Catalog
/-! 18a:6–7. He could say she did not let him, since she needed the document to remarry. The first flag is that he paid; the second that she kept the bill of divorce as proof of divorce. Not everyone who collects a marriage contract collects it in court, where such a note can be written. The first flag is collection in court; the second that the document was torn and annotated. -/
namespace Talmud.SheWouldNotLetMeTearTheGet
open Catalog

def paragraph6 : List String := ["וכי", "תימא", "דאמרינן", "ליה", "אי", "פרעתה", "איבעי", "לך", "למיקרעיה", "אמר", "לן", "לא", "שבקתן", "אמרה", "בעינא", "לאנסובי", "ביה"]
def paragraph7 : List String := ["וכי", "תימא", "אמרינן", "ליה", "איבעי", "לך", "למיקרעיה", "ומכתב", "אגביה", "גיטא", "דנן", "דקרענוהו", "לא", "משום", "דגיטא", "פסולה", "הוא", "אלא", "כי", "היכי", "דלא", "תגבי", "ביה", "זמנא", "אחריתי", "אטו", "כל", "דמגבי", "בבי", "דינא", "מגבי:"]

def words : List String := paragraph6 ++ paragraph7
abbrev excusePlausible (paid wifeKeptGet : Bool) : Bool := paid && wifeKeptGet
abbrev courtCanAnnotate (inCourt torn : Bool) : Bool := inCourt && torn

theorem textualCase (p : Bool) :
    ((words.drop 11).take 6 = ["לא", "שבקתן", "אמרה", "בעינא", "לאנסובי", "ביה"]) ∧
    (excusePlausible true true = true ∧ excusePlausible p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (t : Bool) :
    ((words.drop 42).take 5 = ["אטו", "כל", "דמגבי", "בבי", "דינא"]) ∧
    (courtCanAnnotate false t = false ∧ courtCanAnnotate true true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SheWouldNotLetMeTearTheGet
