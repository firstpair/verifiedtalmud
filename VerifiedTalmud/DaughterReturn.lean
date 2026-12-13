import VerifiedTalmud.Catalog

namespace Talmud.DaughterReturn
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 9:8:2.
MODELING: Use Rav’s distinction between the two return cases for teruma, assuming all the other qualifications for return. The two flags are married into and born into a priestly family. -/

def daughterReturn (p : Person) (married : Prop) (born : Prop) (eats : Prop) := p=rav ∧ ((born ↔ ¬married) ∧ (eats ↔ born))

theorem criterion (married : Prop) (born : Prop) (eats : Prop) (h : daughterReturn rav married born eats) : eats ↔ ¬married := by
  unfold daughterReturn at *
  grind

theorem consequence (married : Prop) (born : Prop) (eats : Prop) : daughterReturn rav married born eats ↔ daughterReturn rav born married (¬eats) := by
  unfold daughterReturn at *
  grind

end Talmud.DaughterReturn
