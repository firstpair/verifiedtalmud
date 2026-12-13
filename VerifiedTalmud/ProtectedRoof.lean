import VerifiedTalmud.Catalog

namespace Talmud.ProtectedRoof
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 8:1:4.
MODELING: Compare the unqualified house exclusion with Eleazar’s classification of fortified roofs. -/

def scope (p : Person) (house : Prop) (roof : Prop) (protectedRoof : Prop) := p=«rabbi-elazar-b-pedat» ∧ (house ∨ (roof ∧ protectedRoof))

theorem additionalLocation (house : Prop) (roof : Prop) (protectedRoof : Prop) : scope «rabbi-elazar-b-pedat» house roof protectedRoof ∧ ¬house ↔ roof ∧ protectedRoof ∧ ¬house := by
  unfold scope at *
  grind

theorem effectOfProtection (house : Prop) (roof : Prop) : (scope «rabbi-elazar-b-pedat» house roof False ↔ scope «rabbi-elazar-b-pedat» house roof True) ↔ (roof → house) := by
  unfold scope at *
  grind

end Talmud.ProtectedRoof
