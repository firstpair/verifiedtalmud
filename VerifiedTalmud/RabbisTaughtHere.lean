import VerifiedTalmud.Catalog
/-! 17a:18. Yes. The Rabbis. -/
namespace Talmud.RabbisTaughtHere
open Catalog

def words : List String := ["תנו", "רבנן"]

abbrev taught4188 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["תנו"]) ∧
    (taught4188 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["רבנן"]) ∧
    (taught4188 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbisTaughtHere
