import VerifiedTalmud.Catalog

namespace Talmud.GiftInstrument
open Catalog

/- SOURCE: Bava Batra 152a:1–3.
MODELING: Shmuel’s doubt concerns reliance exclusively on a deed ineffective after death. Model this potential obstacle alone, not a ruling of invalidity. Contrast Rav’s combined benefits. -/

def objection (p : Person) (exclusive : Prop) (death : Nat) (effect : Nat) := p=«shmuel-(amora)» ∧ (exclusive ∧ death<effect)

theorem criterion (exclusive : Prop) (death : Nat) (effect : Nat) : ¬objection «shmuel-(amora)» exclusive death effect ∧ objection «shmuel-(amora)» exclusive death (effect+1) ↔ exclusive ∧ death=effect := by
  unfold objection at *
  grind

theorem consequence (exclusive : Prop) (death : Nat) (effect : Nat) (h : death<effect) : ¬objection «shmuel-(amora)» exclusive death effect ↔ ¬exclusive := by
  unfold objection at *
  grind

end Talmud.GiftInstrument
