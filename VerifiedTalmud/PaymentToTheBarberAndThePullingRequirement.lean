import VerifiedTalmud.Catalog
/-! 48a:11. Restrict the model to the paid case and the remaining question about pulling the implements. The reply removes the pulling requirement for the cited case. This only models the transaction premise of the misuse argument. -/
namespace Talmud.PaymentToTheBarberAndThePullingRequirement
open Catalog

def words : List String := ["והתניא", "נתנה", "לספר", "מעל", "וספר", "הא", "בעי", "לממשך", "תספורת", "הכא", "במאי", "עסקינן", "בספר", "נכרי", "דלאו", "בר", "משיכה", "הוא"]

abbrev completed76 (paid required pulled : Bool) := paid && (!required || pulled)

theorem textualCase (r : Bool) :
    ((words.drop 1).take 8 = ["נתנה", "לספר", "מעל", "וספר", "הא", "בעי", "לממשך", "תספורת"]) ∧
    (completed76 true r false = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    ((words.drop 9).take 9 = ["הכא", "במאי", "עסקינן", "בספר", "נכרי", "דלאו", "בר", "משיכה", "הוא"]) ∧
    (completed76 true false p = true ∧ (completed76 true true p = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PaymentToTheBarberAndThePullingRequirement
