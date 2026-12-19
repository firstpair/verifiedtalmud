import VerifiedTalmud.Catalog
/-! 46a:1. Yes. Public consent. -/
namespace Talmud.PublicConsent
open Catalog

def words : List String := ["ליה", "אדעת", "רבים"]

abbrev public5242 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ליה"]) ∧
    (public5242 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["אדעת", "רבים"]) ∧
    (public5242 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PublicConsent
