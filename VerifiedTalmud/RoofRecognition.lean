import VerifiedTalmud.Catalog
/-! SOURCE Eruvin 90b:5–9. MODELING Distinguish mere risk of reduction from its being overlooked. The adjacent four-cubit dispute is a separate test. -/
namespace Talmud.RoofRecognition
open Catalog

def scope (p : Person) (d : Nat) := p = «rav» ∨ (p = «shmuel-(amora)» ∧ d ≤ 4)
theorem limit (n : Nat) : scope «rav» n ∧ ¬scope «shmuel-(amora)» n ↔ 4 < n := by
  simp [scope,show «shmuel-(amora)» ≠ «rav» by decide]
def concern (p : Person) (risk visible : Prop) := p = «rava-bar-ulla» ∧ risk ∧ ¬visible
theorem difference (r a b : Prop) :
    (concern «rava-bar-ulla» r a ∧ ¬concern «rava-bar-ulla» r b) ↔ r ∧ ¬a ∧ b := by
  simp only [concern,true_and]
  grind
theorem sameRisk (r : Prop) (h : r) :
    concern «rava-bar-ulla» r False ∧ ¬concern «rava-bar-ulla» r True := by simp [concern,h]

end Talmud.RoofRecognition
