import VerifiedTalmud.Catalog
/-! 48a:6–8. Compare the scope of the prohibition in the proposed proof and its rebuttal. The conditional reading leaves used materials outside this ban. Hold actual insulation absent and compare the rejected seating argument. -/
namespace Talmud.InsulationAndPotentialSeating
open Catalog

def paragraph6 : List String := ["לימא", "מסייע", "ליה", "טומנין", "בגיזי", "צמר", "ובציפי", "צמר", "ובלשונות", "של", "ארגמן", "ובמוכין", "ואין", "מטלטלין", "אותן"]
def paragraph7 : List String := ["אי", "משום", "הא", "לא", "איריא", "הכי", "קאמר", "אם", "לא", "טמן", "בהן", "אין", "מטלטלין", "אותן"]
def paragraph8 : List String := ["אי", "הכי", "מאי", "למימרא", "מהו", "דתימא", "חזי", "למזגא", "עלייהו", "קמ\"ל:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev restriction (conditional used : Bool) := !conditional || !used
abbrev hypothetical (used seat : Bool) := !(used || seat)

theorem textualCase (u : Bool) :
    ((words.drop 3).take 12 = ["טומנין", "בגיזי", "צמר", "ובציפי", "צמר", "ובלשונות", "של", "ארגמן", "ובמוכין", "ואין", "מטלטלין", "אותן"] ∧
     (words.drop 22).take 7 = ["אם", "לא", "טמן", "בהן", "אין", "מטלטלין", "אותן"]) ∧
    (restriction true u ≠ restriction false u ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (s : Bool) :
    ((words.drop 33).take 6 = ["מהו", "דתימא", "חזי", "למזגא", "עלייהו", "קמ\"ל:"]) ∧
    (hypothetical false s ≠ restriction true false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.InsulationAndPotentialSeating
