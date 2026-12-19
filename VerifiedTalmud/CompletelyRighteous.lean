import VerifiedTalmud.Catalog
/-! 8b:1. Completely righteous. He may come to search after it. -/
namespace Talmud.CompletelyRighteous
open Catalog

def words : List String := ["הרי", "זה", "צדיק", "גמור", "דילמא", "בתר", "דבדק", "אתי", "לעיוני", "בתרה"]

abbrev righteous3613 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["הרי", "זה", "צדיק", "גמור"]) ∧
    (righteous3613 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 6 = ["דילמא", "בתר", "דבדק", "אתי", "לעיוני", "בתרה"]) ∧
    (righteous3613 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CompletelyRighteous
