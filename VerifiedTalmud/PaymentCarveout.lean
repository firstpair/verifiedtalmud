import VerifiedTalmud.Catalog

namespace Talmud.PaymentCarveout
open Catalog
set_option autoImplicit false

def comparison (p : Person) (k l n s : Prop) := p=«rabbi-nehunya-b-hakanah» ∧ ((n ↔ l) ∧ (s ↔ ¬k))

theorem tests (k l n s : Prop) (x : comparison «rabbi-nehunya-b-hakanah» k l n s) : (n ∧ ¬s ↔ l ∧ k) ∧ (s ∧ ¬n ↔ ¬k ∧ ¬l) := by
  unfold comparison at *
  grind

theorem caution (k l n s : Prop) (x : comparison «rabbi-nehunya-b-hakanah» k l n s) : ((n ↔ s) ↔ (l ↔ ¬k)) := by
  unfold comparison at *
  grind

end Talmud.PaymentCarveout
