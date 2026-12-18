import VerifiedTalmud.Catalog
/-! 85a:3. The flag says whether it has monetary value. Separated or not makes no difference. -/
namespace Talmud.SeparatedOrNot
open Catalog

def words : List String := ["ואי", "טובת", "הנאה", "אינה", "ממון", "מה", "לי", "הורמו", "מה", "לי", "לא", "הורמו"]

abbrev differs2764 (monetary : Bool) : Bool := monetary

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואי", "טובת", "הנאה", "אינה", "ממון"]) ∧
    (differs2764 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["מה", "לי", "הורמו", "מה", "לי", "לא", "הורמו"]) ∧
    (differs2764 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeparatedOrNot
