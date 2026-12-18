import VerifiedTalmud.Catalog
/-! 43a:1. The flag says whether he admits before the court. He becomes exempt. -/
namespace Talmud.PerhapsHeWillAdmit
open Catalog

def words : List String := ["דלמא", "מודה", "ומיפטר"]

abbrev exempt3001 (admits : Bool) : Bool := admits

theorem textualCase  :
    ((words.drop 0).take 2 = ["דלמא", "מודה"]) ∧
    (exempt3001 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["ומיפטר"]) ∧
    (exempt3001 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PerhapsHeWillAdmit
