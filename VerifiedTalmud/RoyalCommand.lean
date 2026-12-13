import VerifiedTalmud.Catalog

namespace Talmud.RoyalCommand
open Catalog
set_option autoImplicit false

def basis (p : Person) (e c : Prop) := (p=«rabbi-yehudah-b-ilai» ∧ e) ∨ (p=«rabbi-nehorai» ∧ c)

theorem contrast (e c : Prop) : (basis «rabbi-yehudah-b-ilai» e c ∧ ¬ basis «rabbi-nehorai» e c) ↔ e ∧ ¬c := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-nehorai» := by decide
  unfold basis at *
  grind

theorem shared (e c : Prop) : (basis «rabbi-yehudah-b-ilai» e c ↔ basis «rabbi-nehorai» e c) ↔ (e ↔ c) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-nehorai» := by decide
  unfold basis at *
  grind

end Talmud.RoyalCommand
