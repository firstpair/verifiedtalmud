import VerifiedTalmud.Catalog

namespace Talmud.ImmersionSequence
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 3:6:1–2.
MODELING: The anonymous comparison transfers the outcome for the reverse sequence by analogy. Keep Judah’s exemption separate and test the necessity of order invariance. -/

def fits (p : Person) (prior reverseCase analog : Prop) :=
 p=«rabbi-yehudah-b-ilai» ∧ ¬prior ∧ (analog → (prior ↔ reverseCase))

theorem reverseExempt (a b : Prop) (h : fits «rabbi-yehudah-b-ilai» a b True) : ¬b := by
  unfold fits at *
  grind

theorem independent : fits «rabbi-yehudah-b-ilai» False True False ∧ fits «rabbi-yehudah-b-ilai» False False False := by
  unfold fits at *
  grind

end Talmud.ImmersionSequence
