import VerifiedTalmud.Catalog

namespace Talmud.ShortcutPurpose
open Catalog
set_option autoImplicit false

def entry (p : Person) (i s d : Prop) := p=«rav-nachman-b-yaakov» ∧ ((¬i ∧ s → d))

theorem refusal (i s d : Prop) (x : entry «rav-nachman-b-yaakov» i s d) (q : ¬d) : (s → i) ∧ (¬i → ¬s) := by
  unfold entry at *
  grind

theorem limits (i s : Prop) : (entry «rav-nachman-b-yaakov» i s True ∧ entry «rav-nachman-b-yaakov» i s False) ↔ i ∨ ¬s := by
  unfold entry at *
  grind

end Talmud.ShortcutPurpose
