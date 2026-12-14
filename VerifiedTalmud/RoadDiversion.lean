import VerifiedTalmud.Catalog

namespace Talmud.RoadDiversion
open Catalog
set_option autoImplicit false

def passes (p : Person) (r d : Prop) := ¬r ∨ d ∨ p=«rabbi-yochanan-b-napacha»

theorem boundary (r d : Prop) : ¬(passes «rabbi-yehudah-b-ilai» r d ↔ passes «rabbi-yochanan-b-napacha» r d) ↔ r ∧ ¬d := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold passes at *
  grind

theorem restoration (r d : Prop) (x : ¬passes «rabbi-yehudah-b-ilai» r d) : passes «rabbi-yehudah-b-ilai» r True ∧ passes «rabbi-yochanan-b-napacha» r d ∧ r := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold passes at *
  grind

end Talmud.RoadDiversion
