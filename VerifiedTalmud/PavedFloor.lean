import VerifiedTalmud.Catalog

namespace Talmud.PavedFloor
open Catalog
set_option autoImplicit false

def concern (p : Person) (u g : Prop) := p=«amemar» ∧ u ∧ g

theorem absence (u g : Prop) (a : u) : ¬concern «amemar» u g ↔ ¬g := by
  unfold concern at *
  grind

theorem location (u : Prop) : concern «amemar» u True ∧ ¬concern «amemar» u False ↔ u := by
  unfold concern at *
  grind

end Talmud.PavedFloor
