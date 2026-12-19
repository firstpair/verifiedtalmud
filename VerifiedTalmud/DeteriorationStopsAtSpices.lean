import VerifiedTalmud.Catalog
/-! 38a:15–16. Standard deterioration keeps progressing. Once spoiled, they stabilize. -/
namespace Talmud.DeteriorationStopsAtSpices
open Catalog

def paragraph15 : List String := ["קתני", "מיהת", "פירות", "והרקיבו", "מאי", "לאו", "אפילו", "יתר", "מכדי", "חסרונן", "לא", "בכדי", "חסרונן", "והא", "יין", "והחמיץ", "שמן", "והבאיש", "דבש", "והדביש", "דיתר", "מכדי", "חסרונן", "נינהו", "שאני", "הני", "כיון", "דקם", "קם"]
def paragraph16 : List String := ["שמן", "והבאיש", "דבש", "והדביש"]

def words : List String := paragraph15 ++ paragraph16
abbrev keepSelling4432 (stabilized : Bool) : Bool := !stabilized

theorem textualCase  :
    ((words.drop 2).take 2 = ["פירות", "והרקיבו"]) ∧
    (keepSelling4432 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 3 = ["כיון", "דקם", "קם"]) ∧
    (keepSelling4432 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeteriorationStopsAtSpices
