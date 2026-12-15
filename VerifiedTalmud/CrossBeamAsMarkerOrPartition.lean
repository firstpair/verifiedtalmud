import VerifiedTalmud.Catalog
/-! 8b:8–9. The flags mark that the beam serves as a marker and that it serves as a partition. As a marker a diagonal beam is not conspicuous; as a partition it would still count. My reason, a marker, and their reason, a partition: two. -/
namespace Talmud.CrossBeamAsMarkerOrPartition
open Catalog

def paragraph8 : List String := ["ואימא", "טעמא", "דידי", "ואימא", "טעמא", "דידהו", "אימא", "טעמא", "דידי", "קורה", "טעמא", "מאי", "משום", "היכר", "ובאלכסון", "לא", "הוי", "היכר"]
def paragraph9 : List String := ["ואימא", "טעמא", "דידהו", "קורה", "משום", "מאי", "משום", "מחיצה", "ובאלכסון", "נמי", "הוי", "מחיצה"]

def words : List String := paragraph8 ++ paragraph9
abbrev diagonalFit (markerView partitionView : Bool) : Bool := partitionView && !markerView
abbrev reasons (mine theirs : Nat) : Nat := mine + theirs

theorem textualCase (m p : Bool) :
    ((words.drop 14).take 4 = ["ובאלכסון", "לא", "הוי", "היכר"]) ∧
    (diagonalFit m p = true ↔ m = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

theorem consequence (a b : Nat) :
    ((words.drop 18).take 8 = ["ואימא", "טעמא", "דידהו", "קורה", "משום", "מאי", "משום", "מחיצה"]) ∧
    (a = 1 → b = 1 → reasons a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold reasons
  omega

end Talmud.CrossBeamAsMarkerOrPartition
