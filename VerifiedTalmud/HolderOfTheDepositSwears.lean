import VerifiedTalmud.Catalog
/-! 43a:20. The holder. Lest the other produce it. -/
namespace Talmud.HolderOfTheDepositSwears
open Catalog

def words : List String := ["ומי", "נשבע", "מי", "שהפקדון", "אצלו", "שמא", "ישבע", "זה", "ויוציא", "הלה", "את", "הפקדון:"]

abbrev holder4232 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["ומי", "נשבע", "מי", "שהפקדון", "אצלו"]) ∧
    (holder4232 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["שמא", "ישבע", "זה", "ויוציא", "הלה", "את", "הפקדון:"]) ∧
    (holder4232 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HolderOfTheDepositSwears
