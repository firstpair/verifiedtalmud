import VerifiedTalmud.Catalog
/-! 91a:2. In the proposed reconciliation, assessment is unnecessary. If the owner is present it does not matter whether the court assessed. Hold other prerequisites fixed. In this case the owner cannot be judged in absentia even if assessment is waived. -/
namespace Talmud.FlightAndJudicialAssessment
open Catalog

def words : List String := ["ואמינא", "להו", "אנא", "אפילו", "תימא", "רבי", "עקיבא", "הכא", "במאי", "עסקינן", "כגון", "שברח"]

abbrev proceeds121 (requiresAssessment assessed fled : Bool) := (!requiresAssessment || assessed) && !fled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 5).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 4 = ["אפילו", "תימא", "רבי", "עקיבא"]) ∧
    (proceeds121 false a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 2 = ["כגון", "שברח"]) ∧
    (proceeds121 r a true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

end Talmud.FlightAndJudicialAssessment
