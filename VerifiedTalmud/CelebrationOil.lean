import VerifiedTalmud.Catalog

namespace Talmud.CelebrationOil
open Catalog
set_option autoImplicit false

def light (p : Person) (w : Prop) := (p=«rabbi-yehudah-b-ilai» ∧ w) ∨ (p=«rabbi-yose-b-chalafta» ∧ ¬w)

theorem exclusive (w : Prop) : (light «rabbi-yehudah-b-ilai» w ↔ ¬ light «rabbi-yose-b-chalafta» w) ∧ ¬(light «rabbi-yehudah-b-ilai» w ∧ light «rabbi-yose-b-chalafta» w) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold light at *
  grind

theorem change (a b : Prop) : (light «rabbi-yehudah-b-ilai» a ∧ light «rabbi-yose-b-chalafta» b) ↔ (¬light «rabbi-yose-b-chalafta» a ∧ ¬light «rabbi-yehudah-b-ilai» b) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold light at *
  grind

end Talmud.CelebrationOil
