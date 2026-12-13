import VerifiedTalmud.Catalog

namespace Talmud.GeneralPrecedent
open Catalog
set_option autoImplicit false

def precedent (p : Person) (e s j : Prop) := p=«rav» ∧ ((e → s) ∧ (¬e → j) ∧ ¬(s ∧ j))

theorem override (e s j : Prop) (x : precedent «rav» e s j) : (s ↔ e) ∧ (j ↔ ¬e) := by
  unfold precedent at *
  grind

theorem defaultCase (e s j : Prop) (x : precedent «rav» e s j) (y : s) : ¬precedent «rav» False s j ∧ ¬j := by
  unfold precedent at *
  grind

end Talmud.GeneralPrecedent
