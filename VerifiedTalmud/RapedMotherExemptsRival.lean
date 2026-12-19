import VerifiedTalmud.Catalog
/-! 10b:1. Mother. Rival. -/
namespace Talmud.RapedMotherExemptsRival
open Catalog

def words : List String := ["היתה", "אמו", "אנוסת", "אביו", "ונשאת", "לאחיו", "מאביו", "ומת", "זו", "היא", "אמו", "שפוטרת", "צרתה"]

abbrev exempts5295 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["היתה", "אמו", "אנוסת", "אביו"]) ∧
    (exempts5295 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["זו", "היא", "אמו", "שפוטרת", "צרתה"]) ∧
    (exempts5295 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RapedMotherExemptsRival
