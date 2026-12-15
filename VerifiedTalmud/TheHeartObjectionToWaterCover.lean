import VerifiedTalmud.Catalog
/-! 25b:4. Test the proposed cover against the objection that the heart still faces nakedness. This models the objection alone. With exposure to the heart held fixed, neither value of external coverage passes the proposed test. -/
namespace Talmud.TheHeartObjectionToWaterCover
open Catalog

def words : List String := ["ואם", "לאו", "יתכסה", "במים", "ויקרא:", "והרי", "לבו", "רואה", "את", "הערוה"]

abbrev survives78 (covered exposedToHeart : Bool) := covered && !exposedToHeart

theorem textualCase (e : Bool) :
    ((words.drop 2).take 3 = ["יתכסה", "במים", "ויקרא:"] ∧
     (words.drop 5).take 5 = ["והרי", "לבו", "רואה", "את", "הערוה"]) ∧
    (survives78 true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (c : Bool) :
    ((words.drop 2).take 2 = ["יתכסה", "במים"] ∧
     (words.drop 5).take 5 = ["והרי", "לבו", "רואה", "את", "הערוה"]) ∧
    (survives78 c true = survives78 false true ∧ survives78 c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheHeartObjectionToWaterCover
