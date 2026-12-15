import VerifiedTalmud.Catalog
/-! 97b:19. Read the gloss immediately following the phrase about the base. The second gloss describes the inset of the ledge, preserving two separate dimensions. -/
namespace Talmud.VerticalBaseAndHorizontalInset
open Catalog

def words : List String := ["אלא", "חיק", "האמה", "בגובהה", "אמה", "רוחב", "כניסה", "גבולה", "אל", "שפתה", "סביב"]

abbrev baseGloss := (words.drop 3).take 1
abbrev ledgeGloss := (words.drop 6).take 1

theorem textualCase  :
    ((words.drop 0).take 4 = ["אלא", "חיק", "האמה", "בגובהה"]) ∧
    (baseGloss = ["בגובהה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["אמה", "רוחב", "כניסה"]) ∧
    (ledgeGloss = ["כניסה"] ∧ ledgeGloss ≠ baseGloss) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VerticalBaseAndHorizontalInset
