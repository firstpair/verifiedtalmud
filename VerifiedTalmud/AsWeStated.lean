import VerifiedTalmud.Catalog
/-! 54b:5. Asked. As we said. -/
namespace Talmud.AsWeStated
open Catalog

def words : List String := ["גמ׳", "מאי", "טעמא", "כדאמרן:"]

abbrev reason3665 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["גמ׳", "מאי", "טעמא"]) ∧
    (reason3665 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["כדאמרן:"]) ∧
    (reason3665 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsWeStated
