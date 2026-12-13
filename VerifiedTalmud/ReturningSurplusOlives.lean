import VerifiedTalmud.Catalog

namespace Talmud.ReturningSurplusOlives
open Catalog

/- SOURCE: Beitzah 35a:1–4.
MODELING: Use Abbahu's impure handler in both cases and Eliezer's two vat rulings. Treat the remaining olives as returnable exactly to the already impure vat. -/

def returnRule (p : Person) (impureVat : Prop) (returnable : Prop) := p=«rabbi-abahu» ∧ (returnable ↔ impureVat)

def vatTest (p : Person) (impureVat : Prop) (fixedStatus : Prop) := p=Person.eliezer ∧ (fixedStatus ↔ ¬impureVat)

theorem derivedRule (impureVat : Prop) (returnable : Prop) (fixedStatus : Prop) : returnRule «rabbi-abahu» impureVat returnable → vatTest Person.eliezer impureVat fixedStatus → (fixedStatus ↔ ¬returnable) := by
  unfold returnRule vatTest at *
  grind

theorem inferringTheContainer (impureVat : Prop) (returnable : Prop) (fixedStatus : Prop) : returnRule «rabbi-abahu» impureVat returnable → vatTest Person.eliezer impureVat fixedStatus → ∀ v r f, returnRule «rabbi-abahu» v r → vatTest Person.eliezer v f → ¬(f ↔ fixedStatus) → ¬(v ↔ impureVat) ∧ ¬(r ↔ returnable) := by
  unfold returnRule vatTest at *
  grind

end Talmud.ReturningSurplusOlives
