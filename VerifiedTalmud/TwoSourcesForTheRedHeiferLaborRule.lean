import VerifiedTalmud.Catalog
/-! 46a:15. The comparison to the other heifer requires pulling the burden. In the loaded case this reading turns on movement. The direct reading disqualifies for the burden even before movement. The alternatives agree once the burden has been pulled. -/
namespace Talmud.TwoSourcesForTheRedHeiferLaborRule
open Catalog

def words : List String := ["תנאי", "היא", "דאיכא", "דמייתי", "לה", "מעגלה", "איכא", "דמייתי", "לה", "מגופה", "דפרה"]

abbrev disqualifies126 (ownVerse burden pulled : Bool) := burden && (ownVerse || pulled)

theorem textualCase (p : Bool) :
    ((words.drop 0).take 6 = ["תנאי", "היא", "דאיכא", "דמייתי", "לה", "מעגלה"]) ∧
    (disqualifies126 false true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (b p : Bool) :
    ((words.drop 6).take 5 = ["איכא", "דמייתי", "לה", "מגופה", "דפרה"]) ∧
    (disqualifies126 true b p ≠ disqualifies126 false b p ↔ b = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

end Talmud.TwoSourcesForTheRedHeiferLaborRule
