import VerifiedTalmud.Catalog

namespace Talmud.OuterDeposit
open Catalog
set_option autoImplicit false

def deposit (p : Person) (o f i : Prop) := p=«rav» ∧ ((i ↔ o ∧ f))

theorem moved (o f : Prop) : (deposit «rav» o f True ∧ deposit «rav» (¬o) f False) ↔ o ∧ f := by
  unfold deposit at *
  grind

theorem isolate (o i : Prop) (x : deposit «rav» o True i) : (¬i ↔ ¬o) ∧ ¬deposit «rav» o False True := by
  unfold deposit at *
  grind

end Talmud.OuterDeposit
