import VerifiedTalmud.Catalog

namespace Talmud.NextQuantity
open Catalog

/- SOURCE: Menachot 104a:15.
MODELING: Model the limit of what Abaye calls clear on this side. Treat eleven as the next question, not a negative answer. No extension of uncertainty beyond eleven is claimed. -/

def clear (p : Person) (quantity : Nat) (fixed : Prop) := p=abaye ∧ (¬fixed ∨ quantity≤10)

def nextQuestion (quantity : Nat) (fixed : Prop) := fixed ∧ quantity=11

theorem firstUnresolvedIncrement (quantity : Nat) (fixed : Prop) : clear abaye quantity fixed → (¬clear abaye (quantity+1) fixed ↔ nextQuestion (quantity+1) fixed) := by
  unfold clear nextQuestion at *
  grind

theorem whichAssumptionMatters (quantity : Nat) (fixed : Prop) : nextQuestion quantity fixed → ¬clear abaye quantity fixed ∧ clear abaye quantity (¬fixed) := by
  unfold clear nextQuestion at *
  grind

end Talmud.NextQuantity
