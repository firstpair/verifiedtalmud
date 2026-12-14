import VerifiedTalmud.Catalog

namespace Talmud.LevirAfterDivorce
open Catalog
set_option autoImplicit false

def proposals (p : Person) (l g s : Prop) := p=«rav-ashi» ∧ ((l ∧ ¬g ∧ s) ∨ (¬l ∧ g ∧ ¬s))

theorem objection (l g s : Prop) (x : proposals «rav-ashi» l g s) (a : ¬s) : ¬l ∧ g := by
  unfold proposals at *
  grind

theorem distinguish (l g s : Prop) (x : proposals «rav-ashi» l g s) : (g ↔ ¬s) ∧ (g ↔ ¬l) := by
  unfold proposals at *
  grind

end Talmud.LevirAfterDivorce
