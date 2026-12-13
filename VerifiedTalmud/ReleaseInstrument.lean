import VerifiedTalmud.Catalog

namespace Talmud.ReleaseInstrument
open Catalog
set_option autoImplicit false

def position (p : Person) (n r : Prop) := p=«amemar» ∧ n ∧ ¬r

theorem challenge (n r : Prop) (h : position «amemar» n r) : ¬(n → r) ∧ ¬(n ↔ r) := by
  unfold position at *
  grind

theorem separate (n r : Prop) (a : n) : ¬position «amemar» n r ↔ r := by
  unfold position at *
  grind

end Talmud.ReleaseInstrument
