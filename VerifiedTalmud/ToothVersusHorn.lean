import VerifiedTalmud.Catalog
/-! 4a:1. The flag says whether horn. Intends harm. -/
namespace Talmud.ToothVersusHorn
open Catalog

def words : List String := ["ולא", "ראי", "השן", "שאין", "כוונתו", "להזיק", "כראי", "הקרן", "שכוונתו", "להזיק"]

abbrev intent3937 (horn : Bool) : Bool := horn

theorem textualCase  :
    ((words.drop 0).take 6 = ["ולא", "ראי", "השן", "שאין", "כוונתו", "להזיק"]) ∧
    (intent3937 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["כראי", "הקרן", "שכוונתו", "להזיק"]) ∧
    (intent3937 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToothVersusHorn
