import VerifiedTalmud.Catalog
/-! 13b:1. The flag says whether it is brought in partnership. One not brought in partnership. -/
namespace Talmud.NotBroughtInPartnership
open Catalog

def words : List String := ["ודבר", "שאינו", "בא", "בשותפות"]

abbrev substitutes2701 (partnership : Bool) : Bool := !partnership

theorem textualCase  :
    ((words.drop 0).take 1 = ["ודבר"]) ∧
    (substitutes2701 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["שאינו", "בא", "בשותפות"]) ∧
    (substitutes2701 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotBroughtInPartnership
