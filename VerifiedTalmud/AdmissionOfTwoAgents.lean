import VerifiedTalmud.Catalog
/-! 16b:2–3. QUALIFICATION Two attest to writing and one to signature. Vary whether both deliver the document. -/
namespace Talmud.AdmissionOfTwoAgents
open Catalog

def valid (p : Option Person) (both : Bool) := p = some «rabbi-yehudah-b-ilai» ∨ both = true

theorem difference (b : Bool) :
    (valid (some «rabbi-yehudah-b-ilai») b ∧ ¬valid none b) ↔ b = false := by simp [valid]

theorem consensus (b : Bool) :
    (valid (some «rabbi-yehudah-b-ilai») b ∧ valid none b) ↔ b = true := by simp [valid]

end Talmud.AdmissionOfTwoAgents
