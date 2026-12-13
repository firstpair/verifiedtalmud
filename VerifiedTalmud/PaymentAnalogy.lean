import VerifiedTalmud.Catalog

namespace Talmud.PaymentAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 7:1:5.
MODELING: The explanation given for Lakish by analogy across two classes of liabilities. Model only their exclusion of an additional monetary claim. -/

def first (primary : Prop) (payment : Prop) := primary → ¬payment

def analogy (p : Person) (secondary : Prop) (payment : Prop) := p=«rabbi-shimon-b-lakish» ∧ (secondary → ¬payment)

theorem extensionCase (primary : Prop) (secondary : Prop) (payment : Prop) : first primary payment ∧ ¬analogy «rabbi-shimon-b-lakish» secondary payment ↔ payment ∧ secondary ∧ ¬primary := by
  unfold first analogy at *
  grind

theorem combinedScope (primary : Prop) (secondary : Prop) (payment : Prop) : first primary payment ∧ analogy «rabbi-shimon-b-lakish» secondary payment ↔ (primary ∨ secondary → ¬payment) := by
  unfold first analogy at *
  grind

end Talmud.PaymentAnalogy
