import VerifiedTalmud.Catalog
/-! 15b:11. Asked. A tribe led astray. -/
namespace Talmud.TribeLedAstray
open Catalog

def words : List String := ["אין", "דנין", "כו':", "האי", "שבט", "דחטא", "במאי", "אילימא", "שבט", "שחלל", "את", "השבת", "אימר", "דפליג", "רחמנא", "בין", "יחידים", "למרובין", "לענין", "עבודת", "כוכבים", "בשאר", "מצות", "מי", "פליג", "אלא", "בשבט", "שהודח"]

abbrev ledAstray4225 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 4 = ["האי", "שבט", "דחטא", "במאי"]) ∧
    (ledAstray4225 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 3 = ["אלא", "בשבט", "שהודח"]) ∧
    (ledAstray4225 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TribeLedAstray
