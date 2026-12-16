import VerifiedTalmud.Catalog
/-! 76b:1. Continue the four branches from 76a. Adding one mother to each original pair gives Rav Adda bar Ahava’s total. Two more in each of four branches yield the baraita’s sixteen. -/
namespace Talmud.OneAdditionalOrOnePair
open Catalog

def words : List String := ["מוקים", "לה", "בלויה", "ובת", "ישראל", "אלא", "מתניתא", "נימא", "פליגא", "לא", "מאי", "עוד", "אחת", "זוג", "אחת"]

abbrev mothers680 (extra : Nat) := 4*(2+extra)

theorem textualCase  :
    ((words.drop 0).take 5 = ["מוקים", "לה", "בלויה", "ובת", "ישראל"]) ∧
    (mothers680 0 = 8 ∧ mothers680 1 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["לא", "מאי", "עוד", "אחת", "זוג", "אחת"]) ∧
    (mothers680 2 = 16 ∧ mothers680 2 - mothers680 1 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneAdditionalOrOnePair
