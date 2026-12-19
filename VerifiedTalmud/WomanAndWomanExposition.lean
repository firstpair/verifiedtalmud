import VerifiedTalmud.Catalog
/-! 32a:11. The flag says whether they expound; no decree. Decreed. -/
namespace Talmud.WomanAndWomanExposition
open Catalog

def words : List String := ["אנן", "דדרשינן", "אשה", "ואשה", "וכי", "חזיין", "מפרשי", "להו", "לא", "גזרו", "בהו", "רבנן", "אינהו", "דלא", "דרשי", "אשה", "ואשה", "וכי", "חזיין", "לא", "מפרשי", "להו", "גזרו", "בהו", "רבנן"]

abbrev decreed4957 (expound : Bool) : Bool := !expound

theorem textualCase  :
    ((words.drop 0).take 4 = ["אנן", "דדרשינן", "אשה", "ואשה"]) ∧
    (decreed4957 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["אינהו", "דלא", "דרשי", "אשה", "ואשה"]) ∧
    (decreed4957 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomanAndWomanExposition
