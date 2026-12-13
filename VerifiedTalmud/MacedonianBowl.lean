import VerifiedTalmud.Catalog

namespace Talmud.MacedonianBowl
open Catalog
set_option autoImplicit false

def symbols (p : Person) (s g b : Prop) := p=«rabbi-yonah» ∧ (s ∧ g ∧ ¬b)

theorem representation (s g b : Prop) (x : symbols «rabbi-yonah» s g b) : ¬(s → b) ∧ ¬(g → b) := by
  unfold symbols at *
  grind

theorem explanation (s g b r : Prop) (x : symbols «rabbi-yonah» s g b) (k : s ∧ r → b) : ¬r ∧ ¬(g → r) := by
  unfold symbols at *
  grind

end Talmud.MacedonianBowl
