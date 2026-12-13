import VerifiedTalmud.Catalog

namespace Talmud.CompetingPairs
open Catalog
set_option autoImplicit false

def opposed (p : Person) (f g : Prop) := p=«rav-ashi» ∧ f ∧ g

theorem collapse (f g : Prop) (x : opposed «rav-ashi» f g) : ¬(f ∧ ¬g) ∧ ¬(g ∧ ¬f) := by
  unfold opposed at *
  grind

theorem neutral (f g : Prop) (x : opposed «rav-ashi» f g) (s : Prop) : ((f ∧ ¬g → s) ∧ (g ∧ ¬f → ¬s)) ∧ opposed «rav-ashi» g f := by
  unfold opposed at *
  grind

end Talmud.CompetingPairs
