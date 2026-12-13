import VerifiedTalmud.Catalog

namespace Talmud.GriefFormula
open Catalog
set_option autoImplicit false

def phrase (p : Person) (b g : Prop) := p=«rav-ashi» ∧ (b → g)

theorem diagnose (b g : Prop) (h : phrase «rav-ashi» b g) (x : ¬g) : ¬b ∧ phrase «rav-ashi» b True := by
  unfold phrase at *
  grind

theorem limit (b : Prop) : (phrase «rav-ashi» b True ∧ phrase «rav-ashi» b False) ↔ ¬b := by
  unfold phrase at *
  grind

end Talmud.GriefFormula
