import VerifiedTalmud.Catalog

namespace Talmud.ConvertStatus
open Catalog
set_option autoImplicit false

def statuses (p : Person) (r f : Prop) := p=«naaman» ∧ r ∧ ¬f ∨ p=«nebuzaradan» ∧ r ∧ f

theorem distinguish (r f a b : Prop) (x : statuses «naaman» r f) (k : statuses «nebuzaradan» a b) : (r ↔ a) ∧ ¬(f ↔ b) := by
  have distinct : «naaman» ≠ «nebuzaradan» := by decide
  unfold statuses at *
  grind

theorem limit (r f : Prop) (h : statuses «naaman» r f ∨ statuses «nebuzaradan» r f) : (f ↔ statuses «nebuzaradan» r f) ∧ (¬f → r) := by
  have distinct : «naaman» ≠ «nebuzaradan» := by decide
  unfold statuses at *
  grind

end Talmud.ConvertStatus
