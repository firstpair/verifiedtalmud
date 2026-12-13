import VerifiedTalmud.Catalog

namespace Talmud.EggAbsorption
open Catalog
set_option autoImplicit false

def argument (p : Person) (y w : Prop) := p=«bar-kappara» ∧ (y → w)

theorem narrow (y w : Prop) : (¬ argument «bar-kappara» y w ∧ argument «bar-kappara» w y) ↔ y ∧ ¬w := by
  unfold argument at *
  grind

theorem direction (y w : Prop) (x : argument «bar-kappara» y w) (h : y ∨ w) : w ∧ (argument «bar-kappara» False w) := by
  unfold argument at *
  grind

end Talmud.EggAbsorption
