import VerifiedTalmud.Catalog

namespace Talmud.ChariotReadings
open Catalog
set_option autoImplicit false

def reading (p : Person) (c j r : Prop) := (p=«rabbi-yehudah-b-ilai» ∧ (c → r)) ∨ (p=«rabbi-eliezer-b-hyrcanus» ∧ (j → ¬r))

theorem separate (c j r : Prop) (x : reading «rabbi-yehudah-b-ilai» c j r) (y : reading «rabbi-eliezer-b-hyrcanus» c j r) : ¬(c ∧ j) ∧ (j → ¬c) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold reading at *
  grind

theorem openCases (c j : Prop) : (reading «rabbi-yehudah-b-ilai» c j True ∧ reading «rabbi-eliezer-b-hyrcanus» c j True ∧ reading «rabbi-yehudah-b-ilai» c j False ∧ reading «rabbi-eliezer-b-hyrcanus» c j False) ↔ ¬c ∧ ¬j := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold reading at *
  grind

end Talmud.ChariotReadings
