import VerifiedTalmud.Catalog

namespace Talmud.TertiaryExample
open Catalog
set_option autoImplicit false

def exampleCase (p : Person) (h k : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (h ∧ ¬k)

theorem challenge (h k : Prop) (x : exampleCase «rabbi-yochanan-b-napacha» h k) : ¬(h → k) ∧ ¬(h ↔ k) := by
  unfold exampleCase at *
  grind

theorem repair (h k r : Prop) (x : exampleCase «rabbi-yochanan-b-napacha» h k) : (r ∧ h → k) ↔ ¬r := by
  unfold exampleCase at *
  grind

end Talmud.TertiaryExample
