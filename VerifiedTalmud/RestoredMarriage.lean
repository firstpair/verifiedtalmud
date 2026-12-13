import VerifiedTalmud.Catalog

namespace Talmud.RestoredMarriage
open Catalog
set_option autoImplicit false

def mina (p : Person) (r u : Prop) := p=«rabbi-elazar-b-pedat» ∧ (r ∧ u)

theorem qualification (r u : Prop) : (r ∧ ¬mina «rabbi-elazar-b-pedat» r u) ↔ r ∧ ¬u := by
  unfold mina at *
  grind

theorem recovery (u : Prop) : (mina «rabbi-elazar-b-pedat» True u ∧ ¬mina «rabbi-elazar-b-pedat» True False) ↔ u := by
  unfold mina at *
  grind

end Talmud.RestoredMarriage
