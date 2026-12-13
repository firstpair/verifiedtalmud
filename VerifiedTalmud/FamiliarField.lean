import VerifiedTalmud.Catalog

namespace Talmud.FamiliarField
open Catalog

/- SOURCE: Bava Batra 106b:1–3.
MODELING: Scale the field example in units of five. Use Abaye’s reliance on familiarity against the ordinary one-sixth test without asserting that all errors are treated as qualitative praise. -/

def deduct (p : Person) (knownField : Prop) (stated measured : Nat) :=
 p=abaye ∧ ¬knownField ∧ measured<stated ∧ stated ≤ 6*(stated-measured)

theorem scaled (k : Nat) (h : 0<k) (f : Prop) : deduct abaye f (20*k) (15*k) ↔ ¬f := by
  unfold deduct at *
  grind

theorem threshold (n a : Nat) (h : n>0) : deduct abaye False n a ↔ 6*a≤5*n := by
  unfold deduct at *
  grind

end Talmud.FamiliarField
