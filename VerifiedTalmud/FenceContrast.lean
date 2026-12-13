import VerifiedTalmud.Catalog

namespace Talmud.FenceContrast
open Catalog
set_option autoImplicit false

def fence (p : Person) (f s o : Prop) := p=«rabbi-yannai» ∧ ((s ↔ f) ∧ (o ↔ ¬f))

theorem reverse (f s o : Prop) (x : fence «rabbi-yannai» f s o) : ¬(s ↔ o) ∧ (o → ¬f) := by
  unfold fence at *
  grind

theorem switch (a b : Prop) (c d : Prop) (x : fence «rabbi-yannai» False a b) (y : fence «rabbi-yannai» True c d) : ¬(a ↔ c) ∧ ¬(b ↔ d) ∧ (a ↔ d) ∧ (b ↔ c) := by
  unfold fence at *
  grind

end Talmud.FenceContrast
