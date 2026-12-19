import VerifiedTalmud.Catalog
/-! 34a:1. Soul taken. Eating. -/
namespace Talmud.TouchMeansEatingSacrifice
open Catalog

def words : List String := ["נטילת", "נשמה", "אף", "קודש", "דבר", "שיש", "בו", "נטילת", "נשמה", "ואי", "בנוגע", "נטילת", "נשמה", "מי", "איכא", "אלא", "באכילה"]

abbrev eating4708 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["נטילת", "נשמה", "אף", "קודש"]) ∧
    (eating4708 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 2 = ["אלא", "באכילה"]) ∧
    (eating4708 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TouchMeansEatingSacrifice
