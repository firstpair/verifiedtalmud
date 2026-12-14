import VerifiedTalmud.Catalog

namespace Talmud.LionAndRefutation
open Catalog
set_option autoImplicit false

def evaluation (p : Person) (a r u : Prop) := p=«rava» ∧ ((r ↔ ¬a) ∧ (u → ¬r))

theorem sole_survivor (a r u : Prop) (x : evaluation «rava» a r u) (k : u) : a ∧ ¬r := by
  unfold evaluation at *
  grind

theorem preference (a r : Prop) (x : evaluation «rava» a r False) : (evaluation «rava» a r True ↔ a) ∧ evaluation «rava» True False False := by
  unfold evaluation at *
  grind

end Talmud.LionAndRefutation
