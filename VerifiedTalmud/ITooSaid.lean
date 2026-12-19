import VerifiedTalmud.Catalog
/-! 24b:15. To them. I too. -/
namespace Talmud.ITooSaid
open Catalog

def words : List String := ["אמר", "להם", "אף", "אני"]

abbrev agrees5137 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אמר", "להם"]) ∧
    (agrees5137 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["אף", "אני"]) ∧
    (agrees5137 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ITooSaid
