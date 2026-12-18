import VerifiedTalmud.Catalog
/-! 41b:5. The flag says whether it is from garment to garment. Perhaps. -/
namespace Talmud.UntyingFringes
open Catalog

def words : List String := ["שמעת", "מינה", "מתירין", "מבגד", "לבגד", "דלמא", "דאי", "עבד"]

abbrev allowed2760 (garmentToGarment : Bool) : Bool := garmentToGarment

theorem textualCase  :
    ((words.drop 0).take 5 = ["שמעת", "מינה", "מתירין", "מבגד", "לבגד"]) ∧
    (allowed2760 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["דלמא", "דאי", "עבד"]) ∧
    (allowed2760 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntyingFringes
