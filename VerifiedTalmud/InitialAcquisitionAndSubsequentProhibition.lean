import VerifiedTalmud.Catalog
/-! 19a:1–3. Fix the competing positive duty and the negative prohibition. Vary the additional positive command. For the betrothal case use displacement as the ground of effectiveness after the fact. The subsequent act lacks the initial duty. -/
namespace Talmud.InitialAcquisitionAndSubsequentProhibition
open Catalog

def paragraph1 : List String := ["ואין", "עשה", "דוחה", "לא", "תעשה", "ועשה", "אלא", "מן", "האירוסין", "אמאי", "יבא", "עשה", "וידחה", "לא", "תעשה"]
def paragraph2 : List String := ["גזירה", "ביאה", "ראשונה", "אטו", "ביאה", "שניה"]
def paragraph3 : List String := ["תניא", "נמי", "הכי", "אם", "קדמו", "ובעלו", "ביאה", "ראשונה", "קנו", "ואסור", "לקיימן", "בביאה", "שניה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev displaced (duty additionalPositive : Bool) := duty && !additionalPositive
abbrev initialLeave (duty additionalPositive decree : Bool) := displaced duty additionalPositive && !decree

theorem textualCase (a : Bool) :
    ((words.drop 0).take 6 = ["ואין", "עשה", "דוחה", "לא", "תעשה", "ועשה"] ∧
     (words.drop 6).take 4 = ["אלא", "מן", "האירוסין", "אמאי"]) ∧
    (displaced true a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    ((words.drop 15).take 6 = ["גזירה", "ביאה", "ראשונה", "אטו", "ביאה", "שניה"] ∧
     (words.drop 27).take 7 = ["ביאה", "ראשונה", "קנו", "ואסור", "לקיימן", "בביאה", "שניה:"]) ∧
    (initialLeave true false d ≠ displaced true false ↔ d = true ∧ displaced false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.InitialAcquisitionAndSubsequentProhibition
