import VerifiedTalmud.Catalog

namespace Talmud.SilentIntent
open Catalog
set_option autoImplicit false

def intent (s o : Prop) := (s ∧ o)

theorem contrast (s : Prop) : (intent s True ∧ ¬ intent s False) ↔ s := by
  unfold intent at *
  grind

theorem silence (s o : Prop) (x : ¬ intent s o) : (s → ¬o) ∧ (o → ¬s) ∧ ¬ intent False True := by
  unfold intent at *
  grind

end Talmud.SilentIntent
