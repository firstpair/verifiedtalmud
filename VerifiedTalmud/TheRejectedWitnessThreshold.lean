import VerifiedTalmud.Catalog
/-! 3b:15–17. Apply the first testimony’s threshold to the second provisionally, assuming otherwise qualified witnesses. The exposition accepts a single witness for the final testimony. Compare it with the proposed two-witness requirement. -/
namespace Talmud.TheRejectedWitnessThreshold
open Catalog

def paragraph15 : List String := ["תנן", "התם", "שהיה", "בדין"]
def paragraph16 : List String := ["ומה", "עדות", "הראשונה", "שאין", "אוסרתה", "איסור", "עולם", "אינה", "מתקיימת", "בפחות", "משנים", "עדות", "האחרונה", "שאוסרתה", "איסור", "עולם", "אינו", "דין", "שלא", "תתקיים", "בפחות", "משנים"]
def paragraph17 : List String := ["ת\"ל", "(במדבר", "ה,", "יג)", "ועד", "אין", "בה", "כל", "שיש", "בה"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev firstEvidence (n : Nat) : Prop := 2 ≤ n
abbrev finalEvidence (n : Nat) : Prop := 1 ≤ n

theorem textualCase (n : Nat) :
    ((words.drop 4).take 11 = ["ומה", "עדות", "הראשונה", "שאין", "אוסרתה", "איסור", "עולם", "אינה", "מתקיימת", "בפחות", "משנים"] ∧
     (words.drop 20).take 6 = ["אינו", "דין", "שלא", "תתקיים", "בפחות", "משנים"]) ∧
    (¬ firstEvidence n ↔ n = 0 ∨ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold firstEvidence; omega

theorem consequence (n : Nat) :
    ((words.drop 30).take 6 = ["ועד", "אין", "בה", "כל", "שיש", "בה"]) ∧
    (finalEvidence n ∧ ¬ firstEvidence n ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold firstEvidence finalEvidence; omega

end Talmud.TheRejectedWitnessThreshold
