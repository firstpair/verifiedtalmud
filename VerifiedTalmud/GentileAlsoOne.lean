import VerifiedTalmud.Catalog
/-! 13b:1. One. One. -/
namespace Talmud.GentileAlsoOne
open Catalog

def words : List String := ["מה", "עמיתך", "באחת", "אף", "עובד", "כוכבים", "נמי", "באחת"]

abbrev one5502 : Nat := 1

theorem textualCase  :
    ((words.drop 0).take 3 = ["מה", "עמיתך", "באחת"]) ∧
    (one5502 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["אף", "עובד", "כוכבים", "נמי", "באחת"]) ∧
    (one5502 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileAlsoOne
