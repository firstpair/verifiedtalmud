import VerifiedTalmud.Catalog

namespace Talmud.MourningTests
open Catalog
set_option autoImplicit false

def admissible (p : Person) (r w h i : Prop) := p=«shmuel-(amora)» ∧ ((r → h) ∧ (w → i))

theorem both (h i : Prop) : admissible «shmuel-(amora)» True True h i ↔ h ∧ i := by
  unfold admissible at *
  grind

theorem separate (h i : Prop) : (admissible «shmuel-(amora)» True False h i ∧ ¬admissible «shmuel-(amora)» False True h i) ↔ h ∧ ¬i := by
  unfold admissible at *
  grind

end Talmud.MourningTests
