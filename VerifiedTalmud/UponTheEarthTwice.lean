import VerifiedTalmud.Catalog
/-! 127a:8. Twice. A floating uncertainty and a sea mouse. -/
namespace Talmud.UponTheEarthTwice
open Catalog

def words : List String := ["תרתי", "על", "הארץ", "כתיבי"]

abbrev exclusions2667 : List String := ["floating doubt","sea mouse"]

theorem textualCase  :
    ((words.drop 0).take 1 = ["תרתי"]) ∧
    (exclusions2667.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["על", "הארץ", "כתיבי"]) ∧
    (exclusions2667.getLast? = some "sea mouse") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UponTheEarthTwice
