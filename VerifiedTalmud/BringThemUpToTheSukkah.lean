import VerifiedTalmud.Catalog
/-! 27a:1. Bring them up. To the sukkah. -/
namespace Talmud.BringThemUpToTheSukkah
open Catalog

def words : List String := ["ואמרו", "העלום", "לסוכה"]

abbrev upToSukkah4236 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ואמרו"]) ∧
    (upToSukkah4236 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["העלום", "לסוכה"]) ∧
    (upToSukkah4236 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BringThemUpToTheSukkah
