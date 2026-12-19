import VerifiedTalmud.Catalog
/-! 6b:4. Complete. Style. -/
namespace Talmud.CompleteBecauseFirst
open Catalog

def words : List String := ["ואמאי", "קרו", "ליה", "גמורה", "איידי", "דתנא", "רישא", "גמורה", "תנא", "נמי", "סיפא", "גמורה"]

abbrev style5631 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואמאי", "קרו", "ליה", "גמורה"]) ∧
    (style5631 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 8 = ["איידי", "דתנא", "רישא", "גמורה", "תנא", "נמי", "סיפא", "גמורה"]) ∧
    (style5631 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CompleteBecauseFirst
