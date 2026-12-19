import VerifiedTalmud.Catalog
/-! 9b:1. Fulfilled; the flag says whether the wealth was given. Otherwise Abraham would complain. -/
namespace Talmud.GreatPossessionsPromise
open Catalog

def words : List String := ["אותו", "צדיק", "(בראשית", "טו,", "יג)", "ועבדום", "וענו", "אותם", "קיים", "בהם", "ואחרי", "כן", "יצאו", "ברכוש", "גדול", "לא", "קיים", "בהם"]

abbrev complaint3473 (wealthGiven : Bool) : Bool := !wealthGiven

theorem textualCase  :
    ((words.drop 5).take 5 = ["ועבדום", "וענו", "אותם", "קיים", "בהם"]) ∧
    (complaint3473 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 8 = ["ואחרי", "כן", "יצאו", "ברכוש", "גדול", "לא", "קיים", "בהם"]) ∧
    (complaint3473 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GreatPossessionsPromise
