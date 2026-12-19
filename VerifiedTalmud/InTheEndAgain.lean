import VerifiedTalmud.Catalog
/-! 100a:19. Yes. In the end. -/
namespace Talmud.InTheEndAgain
open Catalog

def words : List String := ["סוף", "סוף"]

abbrev ultimately4215 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["סוף"]) ∧
    (ultimately4215 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["סוף"]) ∧
    (ultimately4215 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InTheEndAgain
