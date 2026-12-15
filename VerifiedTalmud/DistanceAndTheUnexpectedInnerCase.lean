import VerifiedTalmud.Catalog
/-! 113a:9. Use the aligned explanation that the outside site is not opposite the entrance. Check only the location condition. Compare the rejected proximity argument with the stated exclusion of the inner case, regardless of alignment. -/
namespace Talmud.DistanceAndTheUnexpectedInnerCase
open Catalog

def words : List String := ["אמרי", "לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "חוץ", "לחומה", "דרחוקי", "רחקה", "אלא", "אפי'", "לפנים", "מן", "החומה", "דקרובי", "קרבה", "ואימא", "תתכשר", "קמ\"ל"]

abbrev proposedFitness (inside : Bool) := inside
abbrev locationFits (inside opposite : Bool) := !inside && opposite

theorem textualCase  :
    ((words.drop 4).take 6 = ["לא", "מיבעיא", "חוץ", "לחומה", "דרחוקי", "רחקה"]) ∧
    (locationFits false false = false ∧ locationFits false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    ((words.drop 10).take 10 = ["אלא", "אפי'", "לפנים", "מן", "החומה", "דקרובי", "קרבה", "ואימא", "תתכשר", "קמ\"ל"]) ∧
    (proposedFitness true ≠ locationFits true o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.DistanceAndTheUnexpectedInnerCase
