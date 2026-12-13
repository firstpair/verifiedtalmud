import VerifiedTalmud.Catalog

namespace Talmud.AkkoStrip
open Catalog
set_option autoImplicit false

def inside (p : Person) (n w s : Prop) := p=«abaye» ∧ (¬n ∨ (w ∧ s))

theorem exception (n w s : Prop) : (inside «abaye» n w s ∧ n) ↔ n ∧ w ∧ s := by
  unfold inside at *
  grind

theorem contrast (n s : Prop) : (inside «abaye» n True s ∧ ¬inside «abaye» n False s) ↔ n ∧ s := by
  unfold inside at *
  grind

end Talmud.AkkoStrip
