import VerifiedTalmud.Catalog

namespace Talmud.LentilMeasure
open Catalog
set_option autoImplicit false

def remnant (p : Person) (u o : Nat) := (p=«rabbi-chiyya» ∨ p=«rav-yitzhak-b-rav-yehudah») ∧ 0<o ∧ o≤u

theorem quantities (a b o : Nat) (h : remnant «rabbi-chiyya» a o) (x : a≤b) : remnant «rav-yitzhak-b-rav-yehudah» b o ∧ 0<b := by
  have distinct : «rabbi-chiyya» ≠ «rav-yitzhak-b-rav-yehudah» := by decide
  unfold remnant at *
  grind

theorem gap (a b o : Nat) (h : 0<o) : (remnant «rabbi-chiyya» a o ∧ ¬remnant «rav-yitzhak-b-rav-yehudah» b o) ↔ b<o ∧ o≤a := by
  have distinct : «rabbi-chiyya» ≠ «rav-yitzhak-b-rav-yehudah» := by decide
  unfold remnant at *
  grind

end Talmud.LentilMeasure
