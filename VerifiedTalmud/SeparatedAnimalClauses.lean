import VerifiedTalmud.Catalog

namespace Talmud.SeparatedAnimalClauses
open Catalog
set_option autoImplicit false

def style (p : Person) (r m u : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((r → u) ∧ (m → ¬u))

theorem rabbis (r m u : Prop) (x : style «rabbi-yochanan-b-napacha» r m u) (k : r) : ¬m ∧ u := by
  unfold style at *
  grind

theorem challenge (r m u : Prop) (x : style «rabbi-yochanan-b-napacha» r m u) (s : Prop) (h : s → m ∨ ¬u) (k : s) : ¬r ∧ ¬u := by
  unfold style at *
  grind

end Talmud.SeparatedAnimalClauses
