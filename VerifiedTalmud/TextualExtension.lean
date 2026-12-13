import VerifiedTalmud.Catalog

namespace Talmud.TextualExtension
open Catalog
set_option autoImplicit false

def grounds (p : Person) (b g i j : Prop) := p=«rav-sheshet» ∧ ((b ∨ g) ∧ (b → i ∧ j) ∧ (g → i))

theorem extension (b g i j : Prop) (x : grounds «rav-sheshet» b g i j) : i ∧ (¬j → g ∧ ¬b) := by
  unfold grounds at *
  grind

theorem limits (j : Prop) : (∃ b g, grounds «rav-sheshet» b g True j) ∧ (¬j → ¬∃ g, grounds «rav-sheshet» True g True j) := by
  unfold grounds at *
  exact ⟨⟨False,True,by grind⟩,by grind⟩

end Talmud.TextualExtension
