import VerifiedTalmud.Catalog

namespace Talmud.DaughterRefusalConcern
open Catalog
set_option autoImplicit false

def caseTest (p : Person) (a r c b : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ((a → r) ∧ (r ∧ c → b))

theorem concern (a r c b : Prop) (x : caseTest «rabbi-yishmael-b-elisha» a r c b) (h : c) (k : a) : b ∧ r := by
  unfold caseTest at *
  grind

theorem constraint (a r c b : Prop) (x : caseTest «rabbi-yishmael-b-elisha» a r c b) (h : ¬b) : (c → ¬a) ∧ (a → ¬c) := by
  unfold caseTest at *
  grind

end Talmud.DaughterRefusalConcern
