import VerifiedTalmud.Catalog

namespace Talmud.ProjectedJambs
open Catalog
set_option autoImplicit false

def challenge (p : Person) (l s c : Prop) := p=«rav-chisda» ∧ (l ∧ ¬s ∧ (c → s))

theorem objection (l s c : Prop) (h : challenge «rav-chisda» l s c) : ¬c ∧ (l ↔ ¬s) := by
  unfold challenge at *
  grind

theorem answer (l s c : Prop) (n : Nat) (h : challenge «rav-chisda» l s c) (k : n≤10 → c) : 11≤n := by
  unfold challenge at *
  grind

end Talmud.ProjectedJambs
