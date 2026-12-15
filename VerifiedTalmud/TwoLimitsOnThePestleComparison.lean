import VerifiedTalmud.Catalog
import VerifiedTalmud.YochanansReversalAndTheEmbeddedShovel
/-! 10a:3. Track availability of each proposed reason separately. The second flag records utensil status. Compare grounds for leniency without inferring a reversal of the schools. -/
namespace Talmud.TwoLimitsOnThePestleComparison
open Catalog

def words : List String := ["ממאי", "דלמא", "לא", "היא", "עד", "כאן", "לא", "קאמרי", "בית", "שמאי", "התם", "אלא", "היכא", "דאיכא", "דקר", "נעוץ", "אבל", "היכא", "דליכא", "דקר", "נעוץ", "לא", "אי", "נמי", "עד", "כאן", "לא", "קאמרי", "בית", "הלל", "הכא", "אלא", "דאיכא", "תורת", "כלי", "עליו", "אבל", "התם", "לא"]

abbrev shovelReason (embedded : Bool) := embedded
abbrev pestleReason (utensil : Bool) := utensil

abbrev parallelWords := (words.drop 0).take 32

theorem textualCase (u : Bool) :
    ((words.drop 11).take 11 = ["אלא", "היכא", "דאיכא", "דקר", "נעוץ", "אבל", "היכא", "דליכא", "דקר", "נעוץ", "לא"] ∧
     parallelWords = ((Talmud.YochanansReversalAndTheEmbeddedShovel.paragraph6).drop 0).take 32) ∧
    (shovelReason false ≠ pestleReason u ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (e u : Bool) :
    ((words.drop 28).take 11 = ["בית", "הלל", "הכא", "אלא", "דאיכא", "תורת", "כלי", "עליו", "אבל", "התם", "לא"]) ∧
    (shovelReason e ≠ pestleReason u ↔ (e = true ∧ u = false) ∨ (e = false ∧ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases u <;> decide

end Talmud.TwoLimitsOnThePestleComparison
