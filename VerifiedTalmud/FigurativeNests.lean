import VerifiedTalmud.Catalog

namespace Talmud.FigurativeNests
open Catalog
set_option autoImplicit false

def interpretation (a b c : Prop) := (a ∧ b ∧ c ∨ ¬a ∧ ¬b ∧ ¬c)

theorem mixed (a b c : Prop) (x : interpretation a b c) : (a ↔ c) ∧ (b ↔ c) := by
  unfold interpretation at *
  grind

theorem switch (a b c : Prop) (x : interpretation a b c) : interpretation (¬a) (¬b) (¬c) ∧ ¬ interpretation (¬a) b c := by
  unfold interpretation at *
  grind

end Talmud.FigurativeNests
