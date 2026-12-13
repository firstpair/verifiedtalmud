import VerifiedTalmud.Catalog
/-! 99b:8–12. Model what a solitary distribution can support in the receiving court. Keep the attempted recognition distinct from a completed one. -/
namespace Talmud.LocalPriestEvidence
open Catalog

def corrected : List String := ["אלא", "אימא", "בקשו", "להעלות", "עבד", "לכהונה", "על", "פי", "חזא", "באתריה", "דר'", "יוסי", "ואזל", "ואסהיד", "באתריה", "דרבי", "יהודה"]

def possible (place : Person) (priest : Bool) := priest = true ∨ place = «rabbi-yose-b-chalafta»
def infers (place : Person) := ∀ k, possible place k → k = true
theorem localRule : infers «rabbi-yehudah-b-ilai» ∧ ¬ infers «rabbi-yose-b-chalafta» := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [infers,possible,h]
theorem switch (k : Bool) :
    (possible «rabbi-yose-b-chalafta» k ∧ ¬ possible «rabbi-yehudah-b-ilai» k) ↔ k = false := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [possible,h]
theorem direction : corrected[2]? = some "בקשו" ∧ corrected[11]? = some "יוסי" ∧
    corrected[16]? = some "יהודה" ∧ (possible «rabbi-yose-b-chalafta» false ∧ infers «rabbi-yehudah-b-ilai») := by
  exact ⟨by decide, by decide, by decide, Or.inr rfl, localRule.1⟩

end Talmud.LocalPriestEvidence
