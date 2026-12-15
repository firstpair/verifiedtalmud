import VerifiedTalmud.Catalog
/-! 86b:8–9. Let only the former add a new oath. Test the proposed inference from the Rabbis’ objection to Rabbi Eliezer. Excessive scrutiny itself supplies the counterexample in the reply. -/
namespace Talmud.TheOathAndTheObjectionToScrutiny
open Catalog

def paragraph8 : List String := ["ת\"ש", "אמרו", "לו", "לרבי", "אליעזר", "אין", "אדם", "דר", "עם", "נחש", "בכפיפה", "אי", "אמרת", "בשלמא", "לכתחלה", "שפיר", "אלא", "אי", "אמרת", "ע\"י", "גלגול", "מאי", "נפקא", "לה", "מינה"]
def paragraph9 : List String := ["דאמרה", "ליה", "כיון", "דקדייקת", "בתראי", "כולי", "האי", "לא", "מצינא", "דאדור", "בהדך"]

def words : List String := paragraph8 ++ paragraph9
abbrev grievance (newOath exacting : Bool) := newOath || exacting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 2 = ["לרבי", "אליעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 6 = ["אין", "אדם", "דר", "עם", "נחש", "בכפיפה"] ∧
     (words.drop 16).take 9 = ["אלא", "אי", "אמרת", "ע\"י", "גלגול", "מאי", "נפקא", "לה", "מינה"]) ∧
    (grievance true e ≠ grievance false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 27).take 9 = ["כיון", "דקדייקת", "בתראי", "כולי", "האי", "לא", "מצינא", "דאדור", "בהדך"]) ∧
    (grievance false true = true ∧ grievance true true = grievance false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOathAndTheObjectionToScrutiny
