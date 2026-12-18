import VerifiedTalmud.Catalog
/-! 26a:9. The flag says whether both cases are needed. No. -/
namespace Talmud.AndItIsNecessary
open Catalog

def words : List String := ["וצריכא"]

abbrev needed2954 (bothCases : Bool) : Bool := bothCases

theorem textualCase  :
    ((words.drop 0).take 1 = ["וצריכא"]) ∧
    (needed2954 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["וצריכא"]) ∧
    (needed2954 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AndItIsNecessary
