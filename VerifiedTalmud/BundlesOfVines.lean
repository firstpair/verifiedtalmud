import VerifiedTalmud.Catalog
/-! 26a:1. The flag says whether it stands on bundles. Bundles of vines. -/
namespace Talmud.BundlesOfVines
open Catalog

def words : List String := ["אי", "נמי", "בחבילי", "זמורות:"]

abbrev lifted3431 (onBundles : Bool) : Bool := onBundles

theorem textualCase  :
    ((words.drop 0).take 2 = ["אי", "נמי"]) ∧
    (lifted3431 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["בחבילי", "זמורות:"]) ∧
    (lifted3431 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BundlesOfVines
