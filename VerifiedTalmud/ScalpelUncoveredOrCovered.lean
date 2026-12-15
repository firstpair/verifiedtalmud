import VerifiedTalmud.Catalog
/-! 130a:4. The first flag marks the reason of affection for the mitzva, the second the reason of suspicion. If affection is the reason, the scalpel must be carried uncovered. If the reason is only to avoid suspicion, carrying it covered before witnesses is fine. The opinion is that of ר"א in the mishna, left unnamed by the project’s rule for that abbreviation. -/
namespace Talmud.ScalpelUncoveredOrCovered
open Catalog

def words : List String := ["גמ׳", "איבעיא", "להו", "טעמא", "דר\"א", "משום", "חבובי", "מצוה", "או", "דילמא", "משום", "חשדא", "למאי", "נפקא", "מינה", "לאתויי", "מכוסה", "ע\"פ", "עדים", "אי", "אמרת", "משום", "חבובי", "מצוה", "מגולה", "אין", "מכוסה", "לא", "אלא", "אי", "אמרת", "משום", "חשדא", "אפי'", "מכוסה", "שפיר", "דמי", "מאי"]

abbrev permittedCovered (byAffection bySuspicion : Bool) : Bool := !byAffection && bySuspicion

theorem textualCase (s : Bool) :
    ((words.drop 24).take 4 = ["מגולה", "אין", "מכוסה", "לא"]) ∧
    (permittedCovered true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 34).take 3 = ["מכוסה", "שפיר", "דמי"]) ∧
    (permittedCovered false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScalpelUncoveredOrCovered
