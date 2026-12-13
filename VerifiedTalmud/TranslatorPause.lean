import VerifiedTalmud.Catalog

namespace Talmud.TranslatorPause
open Catalog
set_option autoImplicit false

def skip (p : Person) (t s : Prop) (r w : Nat) := p=«abaye» ∧ r≤w ∧ (t → s)

theorem difference (s : Prop) (r w : Nat) : (skip «abaye» False s r w ∧ ¬skip «abaye» True s r w) ↔ r≤w ∧ ¬s := by
  unfold skip at *
  grind

theorem extension (t s : Prop) (r w d : Nat) : (skip «abaye» t s r (w+d) ∧ ¬skip «abaye» t s r w) ↔ w<r ∧ r≤w+d ∧ (t → s) := by
  unfold skip at *
  grind

end Talmud.TranslatorPause
