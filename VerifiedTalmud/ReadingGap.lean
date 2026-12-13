import VerifiedTalmud.Catalog

namespace Talmud.ReadingGap
open Catalog
set_option autoImplicit false

def order (p : Person) (g t : Nat) (o : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (t≤g ∧ o)

theorem contrast (g t : Nat) (o : Prop) (x : order «rabbi-yochanan-b-napacha» g t o) : ¬(g<t) ∧ ¬order «rabbi-yochanan-b-napacha» g t (¬o) := by
  unfold order at *
  grind

theorem increase (g t d : Nat) (o : Prop) (x : order «rabbi-yochanan-b-napacha» g t o) : order «rabbi-yochanan-b-napacha» (g+d) t o ∧ t≤g+d := by
  unfold order at *
  grind

end Talmud.ReadingGap
