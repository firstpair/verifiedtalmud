import VerifiedTalmud.Catalog
/-! 36b:8. The two proposed distinguishing criteria are marriage eligibility in the passage and the stated status of parentage. Projection onto the first gives a possible test consistent only with the first ruling. The second criterion supplies a counterexample in the opposite direction. Both are hypothetical restrictions, ruled out together by the two teachings admitting both judges for civil cases. -/
namespace Talmud.WhyTwoSourcesForMonetaryJudges
open Catalog

def words : List String := ["וצריכ'", "דאי", "אשמעינן", "גר", "דראוי", "לבא", "בקהל", "אבל", "ממזר", "אימא", "לא", "ואי", "אשמעינן", "ממזר", "דבא", "מטיפה", "כשרה", "אבל", "גר", "דלא", "בא", "מטיפה", "כשרה", "אימא", "לא", "צריכא:"]

abbrev convert812 := (true,false)
abbrev mamzer812 := (false,true)

theorem textualCase  :
    ((words.drop 0).take 11 = ["וצריכ'", "דאי", "אשמעינן", "גר", "דראוי", "לבא", "בקהל", "אבל", "ממזר", "אימא", "לא"]) ∧
    (∃ test : Bool × Bool → Bool, test convert812 = true ∧ test mamzer812 = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨Prod.fst, by decide⟩

theorem consequence  :
    ((words.drop 11).take 15 = ["ואי", "אשמעינן", "ממזר", "דבא", "מטיפה", "כשרה", "אבל", "גר", "דלא", "בא", "מטיפה", "כשרה", "אימא", "לא", "צריכא:"]) ∧
    (∃ test : Bool × Bool → Bool, test mamzer812 = true ∧ test convert812 = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨Prod.snd, by decide⟩

end Talmud.WhyTwoSourcesForMonetaryJudges
