import VerifiedTalmud.Catalog
/-! 31b:1. Lulavs. Pressing time. -/
namespace Talmud.PressingTimeNoProof
open Catalog

def words : List String := ["בבני", "כרכין", "שהיו", "מורישין", "את", "לולביהן", "לבני", "בניהן", "אמרו", "(להם)", "משם", "ראיה", "אין", "שעת", "הדחק", "ראיה"]

abbrev proof5586 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 6 = ["שהיו", "מורישין", "את", "לולביהן", "לבני", "בניהן"]) ∧
    (proof5586 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["אין", "שעת", "הדחק", "ראיה"]) ∧
    (proof5586 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PressingTimeNoProof
