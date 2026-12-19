import VerifiedTalmud.Catalog
/-! 38b:6. Impossible without birth. Birth in zav. -/
namespace Talmud.TwentySixDaysHardLabor
open Catalog

def words : List String := ["ואי", "אפשר", "שתתקשה", "עשרים", "וששה", "יום", "בלא", "ולד", "ולא", "תהא", "יולדת", "בזוב"]

abbrev days4126 : Nat := 26

theorem textualCase  :
    ((words.drop 0).take 8 = ["ואי", "אפשר", "שתתקשה", "עשרים", "וששה", "יום", "בלא", "ולד"]) ∧
    (days4126 = 26) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["ולא", "תהא", "יולדת", "בזוב"]) ∧
    (days4126 = 26) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwentySixDaysHardLabor
