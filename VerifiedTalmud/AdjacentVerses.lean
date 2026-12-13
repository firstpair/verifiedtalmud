import VerifiedTalmud.Catalog

namespace Talmud.AdjacentVerses
open Catalog
set_option autoImplicit false

def adjacency (p : Person) (g d : Prop) := p=«rav-yosef-b-chiyya» ∧ (¬g → d)

theorem exception (g d : Prop) (x : adjacency «rav-yosef-b-chiyya» g d) (a : ¬g) : d ∧ ¬(d → g) := by
  unfold adjacency at *
  grind

theorem scope (g : Prop) : adjacency «rav-yosef-b-chiyya» g True ∧ adjacency «rav-yosef-b-chiyya» g False ↔ g := by
  unfold adjacency at *
  grind

end Talmud.AdjacentVerses
