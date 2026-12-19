import VerifiedTalmud.Catalog
/-! 2a:6. Asked. Not obligation. -/
namespace Talmud.NotForOwnersObligation
open Catalog

def words : List String := ["גמ׳", "למה", "לי", "למיתנא", "אלא", "שלא", "עלו", "ליתני", "ולא", "עלו", "לבעלים", "לשם", "חובה"]

abbrev taught5324 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["למה", "לי", "למיתנא", "אלא", "שלא", "עלו"]) ∧
    (taught5324 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["ליתני", "ולא", "עלו", "לבעלים", "לשם", "חובה"]) ∧
    (taught5324 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotForOwnersObligation
