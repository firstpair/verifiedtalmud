import VerifiedTalmud.Catalog
/-! 84a:4. Not remove. Married woman. -/
namespace Talmud.NotPermitMarriedWoman
open Catalog

def words : List String := ["ומשום", "גזרה", "לא", "מפקינן", "מיניה", "ושרינן", "אשת", "איש", "לעלמא"]

abbrev permit5553 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["ומשום", "גזרה", "לא", "מפקינן", "מיניה"]) ∧
    (permit5553 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["ושרינן", "אשת", "איש", "לעלמא"]) ∧
    (permit5553 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotPermitMarriedWoman
