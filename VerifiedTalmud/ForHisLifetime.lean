import VerifiedTalmud.Catalog
/-! 71a:1. Yes. His life. -/
namespace Talmud.ForHisLifetime
open Catalog

def words : List String := ["בכדי", "חייו"]

abbrev life4694 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["בכדי"]) ∧
    (life4694 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["חייו"]) ∧
    (life4694 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForHisLifetime
