import VerifiedTalmud.Catalog
/-! 68b:14. Treat prior prohibition as persistent in Rabba’s analogy and evaluate two consecutive observations. Contrast the analogy with restoration on return in the refutation of Ulla. -/
namespace Talmud.ReturnAfterLeavingTheBoundary
open Catalog

def words : List String := ["מאי", "תלמודא", "אמר", "רבה", "כטרפה", "מה", "טרפה", "כיון", "שנטרפה", "שוב", "אין", "לה", "היתר", "אף", "בשר", "כיון", "שיצא", "חוץ", "למחיצתו", "שוב", "אין", "לו", "היתר", "תיובתא", "דעולא", "תיובתא"]

abbrev barred (past outside : Bool) := past || outside

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 1 = ["רבה"]) else
  if p = «ulla» then decide ((words.drop 24).take 1 = ["דעולא"]) else
  false

theorem textualCase (p out : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 5).take 8 = ["מה", "טרפה", "כיון", "שנטרפה", "שוב", "אין", "לה", "היתר"] ∧
     (words.drop 13).take 10 = ["אף", "בשר", "כיון", "שיצא", "חוץ", "למחיצתו", "שוב", "אין", "לו", "היתר"]) ∧
    (barred (barred p out) false = barred p out) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases out <;> decide

theorem consequence (p out : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 13).take 13 = ["אף", "בשר", "כיון", "שיצא", "חוץ", "למחיצתו", "שוב", "אין", "לו", "היתר", "תיובתא", "דעולא", "תיובתא"]) ∧
    (barred p out ≠ out ↔ p = true ∧ out = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases out <;> decide

end Talmud.ReturnAfterLeavingTheBoundary
