import VerifiedTalmud.Catalog

namespace Talmud.DeclarationCarry
open Catalog
set_option autoImplicit false

def includeYear (p : Person) (i c v : Prop) := p=«rabbi-ila-jerusalem» ∧ ((c ↔ ¬i) ∧ v)

theorem diagnose (i c v : Prop) (x : includeYear «rabbi-ila-jerusalem» i c v) : (¬(c ↔ v) ↔ i) ∧ (c → v) := by
  unfold includeYear at *
  grind

theorem change (i c v : Prop) (x : includeYear «rabbi-ila-jerusalem» i c v) : includeYear «rabbi-ila-jerusalem» (¬i) (¬c) v ∧ ¬includeYear «rabbi-ila-jerusalem» (¬i) c v := by
  unfold includeYear at *
  grind

end Talmud.DeclarationCarry
