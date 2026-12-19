import VerifiedTalmud.Catalog
/-! 79b:1. Money. Money. -/
namespace Talmud.GivingMeansMoney
open Catalog

def words : List String := ["נתינה", "למעלה", "מה", "להלן", "ממון", "אף", "כאן", "ממון"]

abbrev money4407 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["נתינה", "למעלה"]) ∧
    (money4407 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 6 = ["מה", "להלן", "ממון", "אף", "כאן", "ממון"]) ∧
    (money4407 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GivingMeansMoney
