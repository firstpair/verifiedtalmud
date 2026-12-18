import VerifiedTalmud.Catalog
/-! 85a:8–9. The flag says whether the offering is of the most sacred order. Some descend and some do not. -/
namespace Talmud.SomeDescendSomeDoNot
open Catalog

def paragraph8 : List String := ["תנן", "וכולן", "שעלו", "חיין", "לגבי", "מזבח", "ירדו", "הא", "שחוטין", "לא", "ירדו", "מאי", "לאו", "ל\"ש", "קדשי", "קדשים", "לא", "שנא", "קדשים", "קלים"]
def paragraph9 : List String := ["לא", "הא", "שחוטין", "מהן", "ירדו", "מהן", "לא", "ירדו", "והא", "כולן", "קתני", "כולם", "אחיין"]

def words : List String := paragraph8 ++ paragraph9
abbrev descends2295 (mostSacred : Bool) := !mostSacred

theorem textualCase  :
    ((words.drop 7).take 4 = ["הא", "שחוטין", "לא", "ירדו"]) ∧
    (descends2295 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 8 = ["לא", "הא", "שחוטין", "מהן", "ירדו", "מהן", "לא", "ירדו"]) ∧
    (descends2295 false = true ∧ descends2295 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SomeDescendSomeDoNot
