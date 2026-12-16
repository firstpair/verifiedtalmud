import VerifiedTalmud.Catalog
/-! 35b:1. Rabbi Levi’s reconciliation begins on 35a. The closing phrase assigns the gift to humanity to the later stage. Treat the descriptions as labels for the two moments surrounding a blessing over food. -/
namespace Talmud.TheTwoOwnersInThePsalms
open Catalog

def words : List String := ["כאן", "לאחר", "ברכה"]

abbrev earth568 (blessed : Bool) := if blessed then "given to people" else "the Lord’s"

theorem textualCase  :
    ((words.drop 0).take 3 = ["כאן", "לאחר", "ברכה"]) ∧
    (earth568 true = "given to people") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 0).take 3 = ["כאן", "לאחר", "ברכה"]) ∧
    (earth568 a = earth568 b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheTwoOwnersInThePsalms
