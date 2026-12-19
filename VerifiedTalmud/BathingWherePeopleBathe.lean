import VerifiedTalmud.Catalog
/-! 90b:1–2. With people. Where people bathe. -/
namespace Talmud.BathingWherePeopleBathe
open Catalog

def paragraph1 : List String := ["ופרומה", "משני", "צדדיה", "ורוחצת", "עם", "בני", "אדם"]
def paragraph2 : List String := ["עם", "בני", "אדם", "ס\"ד", "אלא", "במקום", "שבני", "אדם", "רוחצין"]

def words : List String := paragraph1 ++ paragraph2
abbrev bathes4342 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["ופרומה", "משני", "צדדיה", "ורוחצת", "עם", "בני", "אדם"]) ∧
    (bathes4342 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["אלא", "במקום", "שבני", "אדם", "רוחצין"]) ∧
    (bathes4342 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BathingWherePeopleBathe
