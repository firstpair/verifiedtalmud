import VerifiedTalmud.Catalog

namespace Talmud.TwoProhibitionsReconciled
open Catalog

/- SOURCE: Sanhedrin 86a:15–17.
MODELING: Keep the person-related theft prohibition and the sale prohibition distinct as in the reconciliation. The parallel in the property context applies to a different act. -/

def firstRule (p : Person) (taking : Prop) := p=«rabbi-yoshiah» ∧ taking

def secondRule (p : Person) (sale : Prop) := p=«rabbi-yochanan-b-napacha» ∧ sale

def bothContexts (taking : Prop) (property : Prop) := taking ∧ property

theorem noCompetition (taking : Prop) (sale : Prop) (property : Prop) : bothContexts taking property → (firstRule «rabbi-yoshiah» taking ∧ secondRule «rabbi-yochanan-b-napacha» sale ↔ sale) := by
  unfold firstRule secondRule bothContexts at *
  grind

theorem noSubstitution (taking : Prop) (sale : Prop) (property : Prop) : secondRule «rabbi-yochanan-b-napacha» sale → property → ¬taking → ¬firstRule «rabbi-yoshiah» taking ∧ ¬bothContexts taking property := by
  unfold firstRule secondRule bothContexts at *
  grind

end Talmud.TwoProhibitionsReconciled
