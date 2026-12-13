import VerifiedTalmud.Catalog

namespace Talmud.ConvertAddress
open Catalog
set_option autoImplicit false

def addressing (p : Person) (g m a : Prop) := p=«benjamin-b-astor» ∧ ((g ∧ m → a))

theorem scopeTest (g m a : Prop) (h : addressing «benjamin-b-astor» g m a) (n : ¬a) : (g → ¬m) ∧ (m → ¬g) := by
  unfold addressing at *
  grind

theorem converts (g m : Prop) : (addressing «benjamin-b-astor» g m True ∧ addressing «benjamin-b-astor» g m False) ↔ ¬g ∨ ¬m := by
  unfold addressing at *
  grind

end Talmud.ConvertAddress
