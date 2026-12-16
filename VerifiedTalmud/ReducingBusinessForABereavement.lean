import VerifiedTalmud.Catalog
/-! 22a:14. The sentence finishes on 22b. The choice concerns reducing business activity. The continuation requires a reduction for either parent, limiting the choice in the opening clause. -/
namespace Talmud.ReducingBusinessForABereavement
open Catalog

def words : List String := ["על", "כל", "המתים", "כולן", "רצה", "ממעט", "בעסקו", "רצה", "אינו"]

abbrev complies737 (parent reduced : Bool) := !parent || reduced

theorem textualCase (r : Bool) :
    ((words.drop 0).take 9 = ["על", "כל", "המתים", "כולן", "רצה", "ממעט", "בעסקו", "רצה", "אינו"]) ∧
    (complies737 false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    ((words.drop 7).take 2 = ["רצה", "אינו"]) ∧
    (complies737 p false ≠ complies737 p true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ReducingBusinessForABereavement
