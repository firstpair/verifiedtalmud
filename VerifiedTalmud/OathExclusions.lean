import VerifiedTalmud.Catalog

namespace Talmud.OathExclusions
open Catalog
set_option autoImplicit false

def contrast (p : Person) (v c l : Prop) := p=«rabbi-akiva» ∧ ((c ↔ ¬v) ∧ l)

theorem sanctions (v c l : Prop) (x : contrast «rabbi-akiva» v c l) : (l ∧ ¬c ↔ v) ∧ (c → l ∧ ¬v) := by
  unfold contrast at *
  grind

theorem exclusion (v c l : Prop) (x : contrast «rabbi-akiva» v c l) : contrast «rabbi-akiva» (¬v) (¬c) l ∧ ¬contrast «rabbi-akiva» (¬v) c l := by
  unfold contrast at *
  grind

end Talmud.OathExclusions
