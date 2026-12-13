import VerifiedTalmud.Catalog

namespace Talmud.IndefinitePair
open Catalog

/- SOURCE: Kiddushin 51b:1–4.
MODELING: Contrast interpretations of the Mishnah. Abaye explains the negative result by explicit qualification, Rava can explain it by bare ambiguity. Both allow a simultaneous designation to fail. -/

def indefinitePair (p : Person) (both : Prop) (qualified : Prop) (ambiguous : Prop) :=
 (p=abaye ∧ (both ∨ qualified)) ∨ (p=rava ∧ (both ∨ ambiguous))

theorem contrast (both : Prop) (qualified : Prop) (ambiguous : Prop) : (indefinitePair abaye both qualified ambiguous ↔ ¬indefinitePair rava both qualified ambiguous) ↔ ¬both ∧ (qualified ↔ ¬ambiguous) := by
  have ne : abaye ≠ rava := by decide
  unfold indefinitePair; grind

theorem intersection (both : Prop) (qualified : Prop) (ambiguous : Prop) : indefinitePair abaye both qualified ambiguous ∧ indefinitePair rava both qualified ambiguous ↔ both ∨ (qualified ∧ ambiguous) := by
  have ne : abaye ≠ rava := by decide
  unfold indefinitePair; grind

end Talmud.IndefinitePair
