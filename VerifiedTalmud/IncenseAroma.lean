import VerifiedTalmud.Catalog

namespace Talmud.IncenseAroma
open Catalog
set_option autoImplicit false

def comparison (p : Person) (h v i : Prop) := p=«bar-kappara» ∧ ((h → i) ∧ (h → ¬v))

theorem paradox (v i : Prop) (a : comparison «bar-kappara» True v i) : i ∧ ¬v ∧ ¬(i → v) := by
  unfold comparison at *
  grind

theorem indeterminate (i : Prop) : (comparison «bar-kappara» False True i ∧ comparison «bar-kappara» False False i) ∧ ¬comparison «bar-kappara» True True i := by
  unfold comparison at *
  grind

end Talmud.IncenseAroma
