import VerifiedTalmud.Catalog

namespace Talmud.FineWitnesses
open Catalog
set_option autoImplicit false

def causal (p : Person) (_a w : Prop) := p=«rabbi-elazar-b-shimon» ∧ w

theorem difference (a w : Prop) : causal «rabbi-elazar-b-shimon» a w ∧ ¬(w ∧ ¬a) ↔ a ∧ w := by
  unfold causal at *
  grind

theorem agreement (a w : Prop) : (causal «rabbi-elazar-b-shimon» a w ↔ w ∧ ¬a) ↔ (a → ¬w) := by
  unfold causal at *
  grind

end Talmud.FineWitnesses
