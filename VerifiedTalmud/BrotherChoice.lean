import VerifiedTalmud.Catalog

namespace Talmud.BrotherChoice
open Catalog
set_option autoImplicit false

def choice (p : Person) (c y : Prop) := p=«rav» ∧ ¬(c ↔ y)

theorem free (c : Prop) : choice «rav» c (¬c) ∧ ¬choice «rav» c c := by
  unfold choice at *
  grind

theorem contrast (c y : Prop) (h : choice «rav» c y) : choice «rav» y c ∧ (¬y → c) ∧ (y → ¬c) := by
  unfold choice at *
  grind

end Talmud.BrotherChoice
