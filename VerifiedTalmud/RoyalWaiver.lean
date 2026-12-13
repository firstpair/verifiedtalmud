import VerifiedTalmud.Catalog

namespace Talmud.RoyalWaiver
open Catalog
set_option autoImplicit false

def allowed (p : Person) (k w m : Prop) := p=«rav-ashi» ∧ (m ∨ (w ∧ ¬k))

theorem contrast (w m : Prop) : (allowed «rav-ashi» False w m ∧ ¬ allowed «rav-ashi» True w m) ↔ w ∧ ¬m := by
  unfold allowed at *
  grind

theorem override (k w : Prop) : (allowed «rav-ashi» k w True ∧ ¬ allowed «rav-ashi» k w False) ↔ k ∨ ¬w := by
  unfold allowed at *
  grind

end Talmud.RoyalWaiver
