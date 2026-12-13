import VerifiedTalmud.Catalog

namespace Talmud.ExilarchPriority
open Catalog
set_option autoImplicit false

def priority (p : Person) (c a s : Prop) := p=«rav-huna-the-exilarch» ∧ ((c → a) ∧ ¬s)

theorem distinguish (c a s : Prop) (h : priority «rav-huna-the-exilarch» c a s) (k : c) : a ∧ ¬(a → s) := by
  unfold priority at *
  grind

theorem insufficient (a s : Prop) : (priority «rav-huna-the-exilarch» True a s ∧ priority «rav-huna-the-exilarch» False a s) ↔ a ∧ ¬s := by
  unfold priority at *
  grind

end Talmud.ExilarchPriority
