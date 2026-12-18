import VerifiedTalmud.Catalog
/-! 50b:9. A whole tenth is halved; morning and evening use two tenths, four halves. Two halves offered and two lost. -/
namespace Talmud.HalvesOfTheGriddleCakes
open Catalog

def words : List String := ["הא", "כיצד", "מביא", "עשרון", "שלם", "[מביתו]", "וחוצהו", "ומקריב", "מחצה", "ומחצה", "אבד", "נמצאו", "שני", "חצאין", "קריבין", "ושני", "חצאין", "אובדין"]

abbrev halves2469 (tenths : Nat) : Nat := 2 * tenths
abbrev offered2469 : Nat := 2
abbrev lost2469 : Nat := 2

theorem textualCase  :
    ((words.drop 2).take 9 = ["מביא", "עשרון", "שלם", "[מביתו]", "וחוצהו", "ומקריב", "מחצה", "ומחצה", "אבד"]) ∧
    (halves2469 2 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["נמצאו", "שני", "חצאין", "קריבין", "ושני", "חצאין", "אובדין"]) ∧
    (offered2469 = lost2469 ∧ offered2469 + lost2469 = halves2469 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalvesOfTheGriddleCakes
