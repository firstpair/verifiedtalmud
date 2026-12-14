import VerifiedTalmud.Catalog

namespace Talmud.SabbathCookTiming
open Catalog
set_option autoImplicit false

def edible (p : Person) (d e : Prop) := (p=«rabbi-meir» ∧ e) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (e ↔ d))

theorem earlier (d a b : Prop) (x : edible «rabbi-meir» d a) (y : edible «rabbi-yehudah-b-ilai» d b) : (¬(a ↔ b) ↔ ¬d) ∧ (b → a) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold edible at *
  grind

theorem trace (d e : Prop) (x : edible «rabbi-meir» d e ∨ edible «rabbi-yehudah-b-ilai» d e) (h : ¬e) : ¬d ∧ edible «rabbi-yehudah-b-ilai» d e ∧ ¬edible «rabbi-meir» d e := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold edible at *
  grind

end Talmud.SabbathCookTiming
