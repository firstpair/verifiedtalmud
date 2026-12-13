import VerifiedTalmud.Catalog

namespace Talmud.AttentionDefect
open Catalog
set_option autoImplicit false

def persists (p : Person) (i b t : Prop) := p=«rav-sheshet» ∧ (b ∧ (b → i ∨ t))

theorem explain (i : Prop) : (persists «rav-sheshet» i True False ↔ i) ∧ ¬ persists «rav-sheshet» False True False := by
  unfold persists at *
  grind

theorem uncertain (i t : Prop) (x : persists «rav-sheshet» i True t) : (¬i → t) ∧ (¬t → i) ∧ (persists «rav-sheshet» False True t ↔ t) := by
  unfold persists at *
  grind

end Talmud.AttentionDefect
