import VerifiedTalmud.Catalog

namespace Talmud.TwilightDoubt
open Catalog
set_option autoImplicit false

def resolved (p : Person) (b d w : Prop) := p=«rebbi-mattaniah» ∧ ((d → b) ∧ w)

theorem difference (b w : Prop) : (resolved «rebbi-mattaniah» True True w ∧ ¬ resolved «rebbi-mattaniah» b True w) ↔ w ∧ ¬b := by
  unfold resolved at *
  grind

theorem weekday (b d : Prop) : (¬ resolved «rebbi-mattaniah» b d True ∧ ¬ resolved «rebbi-mattaniah» b d False) ↔ d ∧ ¬b := by
  unfold resolved at *
  grind

end Talmud.TwilightDoubt
