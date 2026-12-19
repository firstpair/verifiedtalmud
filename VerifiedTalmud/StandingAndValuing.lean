import VerifiedTalmud.Catalog
/-! 84a:1. Asked. Standing and valuation. -/
namespace Talmud.StandingAndValuing
open Catalog

def words : List String := ["וליפרקינהו", "וליכסינהו", "בעינן", "העמדה", "והערכה"]

abbrev needs4191 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["וליפרקינהו", "וליכסינהו"]) ∧
    (needs4191 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["בעינן", "העמדה", "והערכה"]) ∧
    (needs4191 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StandingAndValuing
