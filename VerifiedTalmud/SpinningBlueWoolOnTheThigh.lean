import VerifiedTalmud.Catalog
/-! 19a:1. The mishna contrasts spinning on the thigh with ordinary spindle work during the intermediate days. The later discussion of other methods is separate. The test covers only the blue wool for one’s own fringes described here. It does not decide the rule for favors to others. -/
namespace Talmud.SpinningBlueWoolOnTheThigh
open Catalog

def words : List String := ["וטווה", "על", "יריכו", "תכלת", "לציציתו:"]

abbrev spin734 (ownFringes onThigh : Bool) := ownFringes && onThigh

theorem textualCase (t : Bool) :
    ((words.drop 0).take 3 = ["וטווה", "על", "יריכו"]) ∧
    (spin734 true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (o : Bool) :
    ((words.drop 3).take 2 = ["תכלת", "לציציתו:"]) ∧
    (spin734 o true ≠ spin734 o false ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SpinningBlueWoolOnTheThigh
