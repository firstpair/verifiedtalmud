import VerifiedTalmud.Catalog

namespace Talmud.DepositAdmission
open Catalog

/- SOURCE: Bava Batra 149a:4–6.
MODELING: The money excludes exchange. Collapse the inheritance and deathbed routes under Rava’s shared eligibility condition. Contrast the added admission route. -/

def oldRoute (p : Person) (heir pull land meet : Prop) := p=rava ∧ (heir ∨ pull ∨ land ∨ meet)

theorem gap (h p l m a : Prop) : (oldRoute rava h p l m ∨ a) ∧ ¬oldRoute rava h p l m ↔ a ∧ ¬h ∧ ¬p ∧ ¬l ∧ ¬m := by
  unfold oldRoute at *
  grind

theorem refusal (h p l : Prop) : oldRoute rava h p l True ∧ ¬oldRoute rava h p l False ↔ ¬h ∧ ¬p ∧ ¬l := by
  unfold oldRoute at *
  grind

end Talmud.DepositAdmission
