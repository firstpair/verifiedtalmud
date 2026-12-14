import VerifiedTalmud.Catalog
/-! 110b:1. The speaker says it happens every thirty days; days are counted from one return. They declare Moses and his Torah true and themselves liars. -/
namespace Talmud.EveryThirtyDaysInGehenna
open Catalog

def words : List String := ["א\"ל", "כל", "תלתין", "יומין", "מהדרא", "להו", "גיהנם", "כבשר", "בתוך", "קלחת", "ואמרי", "הכי", "משה", "ותורתו", "אמת", "והן", "בדאים:"]

abbrev returnsOn (day : Nat) := decide (day % 30 = 0)
abbrev confession (aboutMoses : Bool) : String := if aboutMoses then "אמת" else "בדאים"

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 12).take 2 = ["משה", "ותורתו"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 1).take 9 = ["כל", "תלתין", "יומין", "מהדרא", "להו", "גיהנם", "כבשר", "בתוך", "קלחת"]) ∧
    (returnsOn 30 = true ∧ returnsOn 60 = true ∧ returnsOn 45 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 12).take 5 = ["משה", "ותורתו", "אמת", "והן", "בדאים:"]) ∧
    (confession true = "אמת" ∧ confession false = "בדאים") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EveryThirtyDaysInGehenna
