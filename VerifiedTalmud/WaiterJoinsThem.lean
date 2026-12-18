import VerifiedTalmud.Catalog
/-! 50b:4. The flag says whether one waiter serves both. The waiter joins them. -/
namespace Talmud.WaiterJoinsThem
open Catalog

def words : List String := ["ב'", "חבורות", "וכו':", "תנא", "אם", "יש", "שמש", "ביניהם", "שמש", "מצרפן:"]

abbrev joined2740 (sharedWaiter : Bool) : Bool := sharedWaiter

theorem textualCase  :
    ((words.drop 0).take 2 = ["ב'", "חבורות"]) ∧
    (joined2740 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 7 = ["תנא", "אם", "יש", "שמש", "ביניהם", "שמש", "מצרפן:"]) ∧
    (joined2740 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaiterJoinsThem
