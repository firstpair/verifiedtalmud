import VerifiedTalmud.Catalog
/-! 15a:10. The first reading restricts the stated provision to a court sale, excluding someone who sold himself. The alternate reading addresses consent. Within the court case, permission in the teaching does not depend on it. -/
namespace Talmud.TwoReadingsOfToHim
open Catalog

def words : List String := ["מ\"ט", "דת\"ק", "דאמר", "מוכר", "עצמו", "אין", "רבו", "מוסר", "לו", "שפחה", "כנענית", "מיעט", "רחמנא", "גבי", "מכרוהו", "ב\"ד", "(שמות", "כא,", "ד)", "אם", "אדוניו", "יתן", "לו", "אשה", "לו", "ולא", "למוכר", "עצמו", "ואידך", "לו", "בעל", "כרחו"]

abbrev first162 (courtSale : Bool) := courtSale
abbrev other162 (courtSale _consents : Bool) := courtSale

theorem textualCase (c : Bool) :
    ((words.drop 24).take 4 = ["לו", "ולא", "למוכר", "עצמו"]) ∧
    (first162 c = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    ((words.drop 28).take 4 = ["ואידך", "לו", "בעל", "כרחו"]) ∧
    (other162 true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoReadingsOfToHim
