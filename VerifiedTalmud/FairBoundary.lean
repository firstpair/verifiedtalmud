import VerifiedTalmud.Catalog

namespace Talmud.FairBoundary
open Catalog
set_option autoImplicit false

def toll (p : Person) (i o t : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((i → t) ∧ (o ↔ t))

theorem reach (i o t : Prop) (h : toll «rabbi-shimon-b-lakish» i o t) : (i → o) ∧ (¬o → ¬i ∧ ¬t) := by
  unfold toll at *
  grind

theorem outside (t : Prop) : toll «rabbi-shimon-b-lakish» False t t ∧ (toll «rabbi-shimon-b-lakish» False True t ↔ t) := by
  unfold toll at *
  grind

end Talmud.FairBoundary
