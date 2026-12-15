import VerifiedTalmud.Catalog
/-! 120a:1. Track the status acquired upon entry. Only removal after entry can distinguish permanent absorption from reversal. Treat restoration as an open alternative. The public status after both transitions coincides with the initial one exactly on the reversible reading. -/
namespace Talmud.AbsorptionByTheBoundaryAndReturn
open Catalog

def words : List String := ["שהכניסה", "לפנים", "והוציאה", "לחוץ", "מהו", "מי", "אמרי", "כיון", "דעיילא", "קלטה", "לה", "מחיצתא", "או", "דלמא", "כיון", "דהדר", "הדר"]

abbrev public70 (lasting entered takenOut : Bool) := entered && (lasting || !takenOut)

theorem textualCase (e o : Bool) :
    ((words.drop 0).take 5 = ["שהכניסה", "לפנים", "והוציאה", "לחוץ", "מהו"] ∧
     (words.drop 7).take 5 = ["כיון", "דעיילא", "קלטה", "לה", "מחיצתא"]) ∧
    ((public70 true e o ≠ public70 false e o) ↔ e = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases o <;> decide

theorem consequence (p : Bool) :
    ((words.drop 12).take 5 = ["או", "דלמא", "כיון", "דהדר", "הדר"]) ∧
    ((public70 p true true = public70 p false false) ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AbsorptionByTheBoundaryAndReturn
