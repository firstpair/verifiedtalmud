import VerifiedTalmud.Catalog

namespace Talmud.LateInspection
open Catalog
set_option autoImplicit false

def barred (p : Person) (c : Prop) := (p=«rabbi-meir» ∨ p=«rabbi-yehudah-b-ilai») ∧ (c ∨ p=«rabbi-meir»)

theorem difference (c : Prop) : ¬(barred «rabbi-meir» c ↔ barred «rabbi-yehudah-b-ilai» c) ↔ ¬c := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold barred at *
  grind

theorem inference (c : Prop) : ((barred «rabbi-meir» c → c) ↔ barred «rabbi-yehudah-b-ilai» c) ∧ (barred «rabbi-yehudah-b-ilai» c → c) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold barred at *
  grind

end Talmud.LateInspection
