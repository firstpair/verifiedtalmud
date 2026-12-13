import VerifiedTalmud.Catalog

namespace Talmud.GivenNames
open Catalog
set_option autoImplicit false

def patriarch (p : Person) (d c : Prop) := p=«abraham» ∧ ¬d ∧ c ∨ p=«isaac» ∧ d ∧ ¬c

theorem contrast (d c : Prop) (x : patriarch «abraham» d c ∨ patriarch «isaac» d c) : (d ↔ ¬c) ∧ (c ↔ patriarch «abraham» d c) := by
  have distinct : «abraham» ≠ «isaac» := by decide
  unfold patriarch at *
  grind

theorem scope (d c : Prop) : ¬patriarch «abraham» d c ∧ ¬patriarch «isaac» d c ↔ (d ↔ c) := by
  have distinct : «abraham» ≠ «isaac» := by decide
  unfold patriarch at *
  grind

end Talmud.GivenNames
