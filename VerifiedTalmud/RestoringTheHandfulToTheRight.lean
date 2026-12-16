import VerifiedTalmud.Catalog
/-! 26a:22. Fix removal with the right hand. The need to return the handful arises when it has been transferred to the left. The repeated left-hand expression follows the return instruction and opens the separate discussion of intent continued on 26b. -/
namespace Talmud.RestoringTheHandfulToTheRight
open Catalog

def words : List String := ["תא", "שמע", "קמץ", "בימינו", "ונתן", "בשמאלו", "יחזיר", "לימינו", "בשמאלו"]

abbrev needsReturn147 (beganRight nowRight : Bool) := beganRight && !nowRight

theorem textualCase (r : Bool) :
    ((words.drop 2).take 6 = ["קמץ", "בימינו", "ונתן", "בשמאלו", "יחזיר", "לימינו"]) ∧
    (needsReturn147 true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 4).take 5 = ["ונתן", "בשמאלו", "יחזיר", "לימינו", "בשמאלו"]) ∧
    ((words.drop 5).take 3 = ["בשמאלו","יחזיר","לימינו"] ∧ words.drop 8 = ["בשמאלו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RestoringTheHandfulToTheRight
