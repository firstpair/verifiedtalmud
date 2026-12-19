import VerifiedTalmud.Catalog
/-! 38b:1. Ordinarily. Emergency. -/
namespace Talmud.JudeaAndGalileeEmergency
open Catalog

def words : List String := ["דסתם", "יהודה", "וגליל", "כשעת", "חירום", "דמו:"]

abbrev emergency4159 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["דסתם", "יהודה", "וגליל"]) ∧
    (emergency4159 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["כשעת", "חירום", "דמו:"]) ∧
    (emergency4159 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudeaAndGalileeEmergency
