import VerifiedTalmud.Catalog

namespace Talmud.LipsAndResolution
open Catalog
set_option autoImplicit false

def distinction (p : Person) (s l g : Prop) := p=«shmuel-(amora)» ∧ ((l → s) ∧ g)

theorem silent (s l g : Prop) (x : distinction «shmuel-(amora)» s l g) (h : ¬s) : ¬l ∧ g ∧ ¬(g → l) := by
  unfold distinction at *
  grind

theorem ordinary (s g : Prop) (x : distinction «shmuel-(amora)» s True g) : distinction «shmuel-(amora)» s False g ∧ s ∧ ¬(distinction «shmuel-(amora)» False True g) := by
  unfold distinction at *
  grind

end Talmud.LipsAndResolution
