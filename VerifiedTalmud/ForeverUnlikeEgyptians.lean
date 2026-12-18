import VerifiedTalmud.Catalog
/-! 77a:3. The flag says whether the line is a ḥalal; count generations. Not after three generations. -/
namespace Talmud.ForeverUnlikeEgyptians
open Catalog

def words : List String := ["גמ׳", "מאי", "לעולם", "מהו", "דתימא", "מידי", "דהוה", "אמצרי", "ואדומי", "מה", "להלן", "לאחר", "שלשה", "דורות", "אף", "כאן", "נמי", "לאחר", "שלשה", "דורות", "קא", "משמע", "לן"]

abbrev permittedAfter2843 (generations : Nat) (halal : Bool) : Bool := !halal && generations ≥ 3

theorem textualCase  :
    ((words.drop 3).take 6 = ["מהו", "דתימא", "מידי", "דהוה", "אמצרי", "ואדומי"]) ∧
    (permittedAfter2843 3 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 9 = ["אף", "כאן", "נמי", "לאחר", "שלשה", "דורות", "קא", "משמע", "לן"]) ∧
    (permittedAfter2843 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForeverUnlikeEgyptians
