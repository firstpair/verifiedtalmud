import VerifiedTalmud.Catalog

namespace Talmud.PossessionSplit
open Catalog

/- SOURCE: Bava Batra 32b:5–8.
MODELING: Use the status quo rule in Abaye’s reply. Compare a new loan after actual repayment with the return of unacceptable coins while the instrument remains effective. The anonymous qualification limits the application. -/

def keeps (respondent : Person) (paid fresh rejected : Prop) :=
  respondent = abaye ∧ paid ∧ fresh ∧ ¬rejected

theorem partition (p f r : Prop) (cases : (p ∧ f ∧ ¬r) ∨ (¬p ∧ r)) :
    (keeps abaye p f r ↔ ¬r) ∧ (¬keeps abaye p f r ↔ ¬p) := by
  unfold keeps
  grind

theorem possessionInsufficient :
    ¬∃ f : Prop → Prop, ∀ p n r, f (n ∨ r) ↔ keeps abaye p n r := by
  rintro ⟨f,h⟩
  have a := h True True False
  have b := h False False True
  simp [keeps] at a b
  contradiction

end Talmud.PossessionSplit
