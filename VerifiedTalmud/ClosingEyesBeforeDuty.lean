import VerifiedTalmud.Catalog
/-! 33a:11–12. The discussion concerns a deliberate attempt to avoid seeing an approaching elder. Ordinary failure to notice is outside that case. Even before the moment to stand, anticipation together with deliberate avoidance triggers the concern expressed by the command to fear. -/
namespace Talmud.ClosingEyesBeforeDuty
open Catalog

def paragraph11 : List String := ["יכול", "יעצים", "עיניו", "כמי", "שלא", "ראהו", "אטו", "ברשיעי", "עסקינן"]
def paragraph12 : List String := ["אלא", "יכול", "יעצים", "עיניו", "מקמי", "דלימטיה", "זמן", "חיובא", "דכי", "מטא", "זמן", "חיובא", "הא", "לא", "חזי", "ליה", "דקאים", "מקמיה", "ת\"ל", "תקום", "ויראת"]

def words : List String := paragraph11 ++ paragraph12
def evadesRespect (foreseesApproach deliberatelyCloses : Bool) : Bool := foreseesApproach && deliberatelyCloses

theorem textualCase  :
    ((words.drop 0).take 6 = ["יכול", "יעצים", "עיניו", "כמי", "שלא", "ראהו"]) ∧
    (evadesRespect false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (foreseesApproach deliberatelyCloses : Bool) :
    ((words.drop 11).take 6 = ["יעצים", "עיניו", "מקמי", "דלימטיה", "זמן", "חיובא"] ∧
     (words.drop 28).take 2 = ["תקום", "ויראת"]) ∧
    (evadesRespect foreseesApproach deliberatelyCloses = true ↔ foreseesApproach = true ∧ deliberatelyCloses = true) := by
  refine ⟨by decide, ?_⟩
  cases foreseesApproach <;> cases deliberatelyCloses <;> decide

end Talmud.ClosingEyesBeforeDuty
