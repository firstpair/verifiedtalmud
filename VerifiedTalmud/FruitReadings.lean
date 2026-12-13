import VerifiedTalmud.Catalog

namespace Talmud.FruitReadings
open Catalog
set_option autoImplicit false

/- Token labels only. true denotes the clay image and false the spoilage image. -/
def report (p : Person) (clayFirst clayLast : Prop) :=
  p = «rabbi-elazar-b-pedat» ∧ clayFirst ∧ ¬clayLast

def variant (a b : Prop) := ¬a ∧ b

theorem invariant (a b : Prop) :
    (report «rabbi-elazar-b-pedat» a b ∨ variant a b) ↔ ¬(a ↔ b) := by
  unfold report variant
  grind

theorem order_decides (a b : Prop) (h : ¬(a ↔ b)) :
    (report «rabbi-elazar-b-pedat» a b ↔ a) ∧ (variant a b ↔ b) := by
  unfold report variant
  grind

theorem unordered_insufficient :
    ¬∃ f : Prop → Prop, ∀ a b, ¬(a ↔ b) →
      (f (a ∨ b) ↔ report «rabbi-elazar-b-pedat» a b) := by
  rintro ⟨f,h⟩
  have x := h True False (by simp)
  have y := h False True (by simp)
  simp [report] at x y
  contradiction

end Talmud.FruitReadings
