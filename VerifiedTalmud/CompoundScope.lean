import VerifiedTalmud.Catalog

namespace Talmud.CompoundScope
open Catalog
set_option autoImplicit false

def forbidden (p : Person) (i : Prop) := p=«rabbi-yehudah-b-ilai» ∨ (p=«shmuel-(amora)» ∧ i)

theorem alignment (i : Prop) : (forbidden «shmuel-(amora)» i ↔ forbidden «rabbi-yehudah-b-ilai» i) ↔ i := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shmuel-(amora)» := by decide
  unfold forbidden at *
  grind

theorem opposite (i : Prop) : ¬((forbidden «shmuel-(amora)» i ↔ forbidden «rabbi-yehudah-b-ilai» i) ↔ (forbidden «shmuel-(amora)» i ↔ forbidden «shimon-bar-yochai» i)) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shmuel-(amora)» := by decide
  have a : «shimon-bar-yochai» ≠ «shmuel-(amora)» := by decide
  have b : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold forbidden at *
  grind

end Talmud.CompoundScope
