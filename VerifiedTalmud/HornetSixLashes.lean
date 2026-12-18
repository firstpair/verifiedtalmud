import VerifiedTalmud.Catalog
/-! 24b:1. The flag says whether it is a hornet rather than an ant. We expound where possible. -/
namespace Talmud.HornetSixLashes
open Catalog

def words : List String := ["צירעה", "לוקה", "שש", "א\"ל", "כל", "היכא", "דאיכא", "למדרש", "דרשינן", "ולא", "מוקמינן", "בלאוי", "יתירי"]

abbrev lashes3027 (hornet : Bool) : Nat := if hornet then 6 else 5

theorem textualCase  :
    ((words.drop 0).take 3 = ["צירעה", "לוקה", "שש"]) ∧
    (lashes3027 true = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["כל", "היכא", "דאיכא", "למדרש", "דרשינן"]) ∧
    (lashes3027 false = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HornetSixLashes
