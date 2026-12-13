import VerifiedTalmud.Catalog

namespace Talmud.PlantingRoot
open Catalog
set_option autoImplicit false

def lineage (p : Person) (t e r : Prop) := p=«rabbi-abba» ∧ ((t → e) ∧ (e → r))

theorem transmission (t e r : Prop) (x : lineage «rabbi-abba» t e r) (h : ¬r) : ¬e ∧ ¬t := by
  unfold lineage at *
  grind

theorem otherOrigins (t r : Prop) : (∃ e : Prop, lineage «rabbi-abba» t e r) ↔ (t → r) := by
  unfold lineage at *
  constructor
  · grind
  · intro hyp
    exact ⟨t, by grind⟩

end Talmud.PlantingRoot
