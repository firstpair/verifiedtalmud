import VerifiedTalmud.Catalog

namespace Talmud.HallelOccasion
open Catalog
set_option autoImplicit false

def occasion (p : Person) (s j : Prop) := (p=«rabbi-eliezer-b-hyrcanus» ∧ s) ∨ (p=«rabbi-yehudah-b-ilai» ∧ j)

theorem first (s j : Prop) (x : ¬(s ∧ j)) (h : occasion «rabbi-eliezer-b-hyrcanus» s j) : ¬occasion «rabbi-yehudah-b-ilai» s j := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold occasion at *
  grind

theorem repeatable (s j : Prop) : (occasion «rabbi-eliezer-b-hyrcanus» s j ∧ occasion «rabbi-yehudah-b-ilai» s j) ↔ s ∧ j := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold occasion at *
  grind

end Talmud.HallelOccasion
