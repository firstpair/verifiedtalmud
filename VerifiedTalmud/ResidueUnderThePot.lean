import VerifiedTalmud.Catalog
/-! 48a:1. True denotes olive residue and false sesame. The distinction concerns upward heating. Assume actual insulation excluded for both, as in the preceding discussion. Compare the cases of placement alone. -/
namespace Talmud.ResidueUnderThePot
open Catalog

def words : List String := ["אסוקי", "הבלא", "דזיתים", "מסקי", "הבלא", "דשומשמין", "לא", "מסקי", "הבלא"]

abbrev rises (olive : Bool) := olive
abbrev permitted (olive insulated : Bool) := !insulated && !rises olive

theorem textualCase  :
    ((words.drop 2).take 3 = ["דזיתים", "מסקי", "הבלא"] ∧
     (words.drop 5).take 4 = ["דשומשמין", "לא", "מסקי", "הבלא"]) ∧
    (rises true = true ∧ rises false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    ((words.drop 0).take 2 = ["אסוקי", "הבלא"]) ∧
    (permitted true i ≠ permitted false i ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ResidueUnderThePot
