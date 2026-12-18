import VerifiedTalmud.Catalog
/-! 18a:1. The flag says whether between them. A crisis. -/
namespace Talmud.JudeaAndGalileeLikeCrisis
open Catalog

def words : List String := ["דסתם", "יהודה", "וגליל", "כשעת", "חירום", "דמו"]

abbrev crisis3427 (judeaGalilee : Bool) : Bool := judeaGalilee

theorem textualCase  :
    ((words.drop 0).take 3 = ["דסתם", "יהודה", "וגליל"]) ∧
    (crisis3427 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["כשעת", "חירום", "דמו"]) ∧
    (crisis3427 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudeaAndGalileeLikeCrisis
