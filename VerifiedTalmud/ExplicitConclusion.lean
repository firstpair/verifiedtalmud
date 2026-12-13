import VerifiedTalmud.Catalog

namespace Talmud.ExplicitConclusion
open Catalog
set_option autoImplicit false

def ruling (p : Person) (g r : Prop) := p=«rav» ∧ (g → r)

theorem localOnly (g : Prop) : ruling «rav» g True ∧ ruling «rav» False True := by
  unfold ruling at *
  grind

theorem test (g r : Prop) (h : ruling «rav» g r) (x : ¬r) : ¬g ∧ ¬ruling «rav» True r := by
  unfold ruling at *
  grind

end Talmud.ExplicitConclusion
