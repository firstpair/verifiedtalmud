import VerifiedTalmud.Catalog
/-! 109a:9. Tear. No violation. -/
namespace Talmud.UdderNotTornNoViolation
open Catalog

def words : List String := ["מתני׳", "הכחל", "קורעו", "ומוציא", "את", "חלבו", "לא", "קרעו", "אינו", "עובר", "עליו", "הלב", "קורעו", "ומוציא", "את", "דמו", "לא", "קרעו", "אינו", "עובר", "עליו:", "גמ׳"]

abbrev violates5665 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 5 = ["הכחל", "קורעו", "ומוציא", "את", "חלבו"]) ∧
    (violates5665 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["לא", "קרעו", "אינו", "עובר", "עליו"]) ∧
    (violates5665 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UdderNotTornNoViolation
