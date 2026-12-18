import VerifiedTalmud.Catalog
/-! 26b:16. Compare the proposal based solely on objection with the requirement of an act within the statutory category. Hold other requirements fixed. In the excluded case described here the husband objects, but the warning does not concern the qualifying act. -/
namespace Talmud.ObjectionAloneAndTheWarning
open Catalog

def words : List String := ["לעולם", "לשקינא", "לה", "דרך", "אברים", "ומהו", "דתימא", "בקפידא", "דבעל", "תליא", "רחמנא", "ובעל", "הא", "קא", "קפיד", "קמשמע", "לן"]

abbrev warning1351 (objected qualifyingAct : Bool) := objected && qualifyingAct

theorem textualCase (o : Bool) :
    ((words.drop 5).take 6 = ["ומהו", "דתימא", "בקפידא", "דבעל", "תליא", "רחמנא"]) ∧
    (warning1351 o true = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o q : Bool) :
    ((words.drop 11).take 6 = ["ובעל", "הא", "קא", "קפיד", "קמשמע", "לן"]) ∧
    (warning1351 o q ≠ o ↔ o = true ∧ q = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases q <;> decide

end Talmud.ObjectionAloneAndTheWarning
