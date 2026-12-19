import VerifiedTalmud.Catalog
/-! 148b:18. Yes. It was asked. -/
namespace Talmud.ItWasAsked
open Catalog

def words : List String := ["איבעיא", "להו"]

abbrev asked3881 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["איבעיא"]) ∧
    (asked3881 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["להו"]) ∧
    (asked3881 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItWasAsked
