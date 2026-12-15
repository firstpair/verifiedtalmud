import VerifiedTalmud.Catalog
/-! 12a:1. Combine presence under the hand analogy with an agency route for benefits. Assume other delivery conditions. Treat the gift as beneficial and compare both transfers at the same level of presence. -/
namespace Talmud.CourtyardAsHandAndAgent
open Catalog

def words : List String := ["חצר", "איתרבאי", "משום", "יד", "ולא", "גרעה", "משליחות", "גבי", "גט", "דחוב", "הוא", "לה", "אין", "חבין", "לאדם", "אלא", "בפניו", "גבי", "מתנה", "דזכות", "הוא", "לו", "זכין", "לאדם", "שלא", "בפניו"]

abbrev receives (present beneficial : Bool) := present || beneficial

theorem textualCase (p : Bool) :
    ((words.drop 0).take 7 = ["חצר", "איתרבאי", "משום", "יד", "ולא", "גרעה", "משליחות"] ∧
     (words.drop 7).take 10 = ["גבי", "גט", "דחוב", "הוא", "לה", "אין", "חבין", "לאדם", "אלא", "בפניו"]) ∧
    (receives p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 17).take 9 = ["גבי", "מתנה", "דזכות", "הוא", "לו", "זכין", "לאדם", "שלא", "בפניו"]) ∧
    (receives p true ≠ receives p false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CourtyardAsHandAndAgent
