import VerifiedTalmud.Catalog
/-! 26b:7. In the case of forgotten phylacteries the two named parts are treated alike before washing. Quantify over both alternatives. The precaution concerns possible inadvertent hand contact. In this case washing resolves it for both parts at once. -/
namespace Talmud.BothPartsAwaitWashing
open Catalog

def words : List String := ["ת\"ר", "שכח", "ושמש", "מטתו", "בתפילין", "אינו", "אוחז", "לא", "ברצועה", "ולא", "בקציצה", "עד", "שיטול", "ידיו", "ויטלם", "מפני", "שהידים", "עסקניות", "הן:"]

inductive Part911 where | strap | box deriving DecidableEq
abbrev grasp911 (_part : Part911) (washed : Bool) := washed

theorem textualCase  :
    ((words.drop 5).take 6 = ["אינו", "אוחז", "לא", "ברצועה", "ולא", "בקציצה"]) ∧
    (∀ p : Part911, grasp911 p false = false) := by
  refine ⟨by decide, ?_⟩
  intro p
  rfl

theorem consequence (washed : Bool) :
    ((words.drop 11).take 8 = ["עד", "שיטול", "ידיו", "ויטלם", "מפני", "שהידים", "עסקניות", "הן:"]) ∧
    ((grasp911 .strap washed = true ∨ grasp911 .box washed = true) ↔ washed = true) := by
  refine ⟨by decide, ?_⟩
  cases washed <;> decide

end Talmud.BothPartsAwaitWashing
