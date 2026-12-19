import VerifiedTalmud.Catalog
/-! 53a:19. Yes. Yes. -/
namespace Talmud.ItWasStated
open Catalog

def words : List String := ["איתמר"]

abbrev stated4168 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["איתמר"]) ∧
    (stated4168 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["איתמר"]) ∧
    (stated4168 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItWasStated
