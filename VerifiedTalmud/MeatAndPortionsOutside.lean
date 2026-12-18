import VerifiedTalmud.Catalog
/-! 109b:6. The flag says whether it is the altar portions. For the portions. -/
namespace Talmud.MeatAndPortionsOutside
open Catalog

def words : List String := ["המקריב", "קדשים", "ואימורים", "בחוץ", "חייב:"]

abbrev liable3383 (portions : Bool) : Bool := portions

theorem textualCase  :
    ((words.drop 0).take 4 = ["המקריב", "קדשים", "ואימורים", "בחוץ"]) ∧
    (liable3383 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 1 = ["חייב:"]) ∧
    (liable3383 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeatAndPortionsOutside
