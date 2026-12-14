import VerifiedTalmud.Catalog

namespace Talmud.AscendingDirectiveCases
open Catalog
set_option autoImplicit false

def ladder (p : Person) (g t s : Prop) := p=«rav-ashi» ∧ ((g → t) ∧ (t → s) ∧ ¬s)

theorem earlier (g t s : Prop) (x : ladder «rav-ashi» g t s) : ¬g ∧ ¬t := by
  unfold ladder at *
  grind

theorem reconstruction (g t s : Prop) (x : ladder «rav-ashi» g t s) (a : Prop) (k : a → g ∨ t ∨ s) : ¬a ∧ ¬(¬s → a) := by
  unfold ladder at *
  grind

end Talmud.AscendingDirectiveCases
