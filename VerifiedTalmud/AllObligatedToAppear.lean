import VerifiedTalmud.Catalog
/-! 2a:1. All; the flag says whether one is a deaf-mute. A deaf-mute is exempt. -/
namespace Talmud.AllObligatedToAppear
open Catalog

def words : List String := ["מתני׳", "הכל", "חייבין", "בראייה", "חוץ", "מחרש", "שוטה", "וקטן", "וטומטום", "ואנדרוגינוס", "ונשים", "ועבדים", "שאינם", "משוחררים", "החיגר", "והסומא", "והחולה", "והזקן", "ומי", "שאינו", "יכול", "לעלות", "ברגליו"]

abbrev obligated3463 (deafMute : Bool) : Bool := !deafMute

theorem textualCase  :
    ((words.drop 1).take 3 = ["הכל", "חייבין", "בראייה"]) ∧
    (obligated3463 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["חוץ", "מחרש", "שוטה", "וקטן"]) ∧
    (obligated3463 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllObligatedToAppear
