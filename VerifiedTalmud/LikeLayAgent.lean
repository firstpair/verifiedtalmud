import VerifiedTalmud.Catalog
/-! 21a:1. A layman. Consent. -/
namespace Talmud.LikeLayAgent
open Catalog

def words : List String := ["כהדיוט", "מדעת", "דמי"]

abbrev consent4655 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["כהדיוט"]) ∧
    (consent4655 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["מדעת", "דמי"]) ∧
    (consent4655 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeLayAgent
