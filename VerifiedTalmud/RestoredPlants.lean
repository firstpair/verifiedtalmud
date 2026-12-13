import VerifiedTalmud.Catalog

namespace Talmud.RestoredPlants
open Catalog
set_option autoImplicit false

def returns (p : Person) (o u : Prop) := p=«hizkiyah-b-hiyya» ∧ o ∧ u

theorem redeemer (o u : Prop) : u ∧ ¬returns «hizkiyah-b-hiyya» o u ↔ u ∧ ¬o := by
  unfold returns at *
  grind

theorem endpoint (o u : Prop) (h : returns «hizkiyah-b-hiyya» o u) : o ∧ ¬returns «hizkiyah-b-hiyya» o False ∧ ¬returns «hizkiyah-b-hiyya» False u := by
  unfold returns at *
  grind

end Talmud.RestoredPlants
