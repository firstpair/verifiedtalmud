import VerifiedTalmud.Catalog
/-! 18a:7. Use integral cubits and treat four as within the radius. Compare the person responsible for burial with a visitor at five cubits. -/
namespace Talmud.BeyondTheGraveRadius
open Catalog

def words : List String := ["התם", "תוך", "ארבע", "[אמות]", "הוא", "דאסור", "חוץ", "לארבע", "אמות", "חייב", "דאמר", "מר", "מת", "תופס", "ד'", "אמות", "לק\"ש", "הכא", "חוץ", "לד'", "אמות", "נמי", "פטור:"]

abbrev requiredShema (mourner : Bool) (distance : Nat) := mourner = false ∧ 4 < distance

theorem textualCase (d : Nat) :
    ((words.drop 1).take 9 = ["תוך", "ארבע", "[אמות]", "הוא", "דאסור", "חוץ", "לארבע", "אמות", "חייב"]) ∧
    (requiredShema false d ↔ 5 ≤ d) := by
  refine ⟨by decide, ?_⟩
  simp [requiredShema]; omega

theorem consequence  :
    ((words.drop 17).take 6 = ["הכא", "חוץ", "לד'", "אמות", "נמי", "פטור:"]) ∧
    (requiredShema false 5 ∧ ¬ requiredShema true 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeyondTheGraveRadius
