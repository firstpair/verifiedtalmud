import VerifiedTalmud.Catalog

namespace Talmud.DerivativeVow
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 6:6:1–2.
MODELING: Use Shimon ben Eleazar’s interpretation of ordinary product names. Hold the special designation of particular olives and grapes separate. -/

def extendsVow (p : Person) (raw product specific : Prop) := p=«rabbi-shimon-b-elazar» ∧ (specific ∨ (¬raw ∧ product))

theorem ordinary (a b : Prop) : extendsVow «rabbi-shimon-b-elazar» a b False ↔ ¬a ∧ b := by
  unfold extendsVow at *
  grind

theorem explicitCase (p : Prop) : extendsVow «rabbi-shimon-b-elazar» True p True ∧ ¬extendsVow «rabbi-shimon-b-elazar» True p False := by
  unfold extendsVow at *
  grind

end Talmud.DerivativeVow
