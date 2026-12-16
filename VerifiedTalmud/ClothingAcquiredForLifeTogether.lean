import VerifiedTalmud.Catalog
/-! 54a:20. Wearing the clothing while living together is the purpose recognized by this explanation. Even prior use while together does not extend the grant to removal upon leaving. -/
namespace Talmud.ClothingAcquiredForLifeTogether
open Catalog

def words : List String := ["מאי", "טעמא", "כי", "אקני", "לה", "אדעתא", "למיקם", "קמיה", "אדעתא", "למשקל", "ולמיפק", "לא", "אקני", "לה:"]

abbrev scope427 (together leaving : Bool) := together && !leaving

theorem textualCase  :
    ((words.drop 2).take 6 = ["כי", "אקני", "לה", "אדעתא", "למיקם", "קמיה"]) ∧
    (scope427 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 8).take 6 = ["אדעתא", "למשקל", "ולמיפק", "לא", "אקני", "לה:"]) ∧
    (scope427 t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ClothingAcquiredForLifeTogether
