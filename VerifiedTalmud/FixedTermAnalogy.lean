import VerifiedTalmud.Catalog

namespace Talmud.FixedTermAnalogy
open Catalog

/- SOURCE: Nedarim 86a:4–5.
MODELING: Compare a field with the target case that lacks both present unilateral control and a fixed endpoint. Ashi adds the second distinction to the comparison. -/

def first (control : Prop) := ¬control

def both (p : Person) (control : Prop) (fixedTime : Prop) := p=«rav-ashi» ∧ ¬control ∧ ¬fixedTime

theorem unresolvedMismatch (control : Prop) (fixedTime : Prop) : first control ∧ ¬both «rav-ashi» control fixedTime ↔ ¬control ∧ fixedTime := by
  unfold first both at *
  grind

theorem necessaryRevision (control : Prop) (fixedTime : Prop) : ¬both «rav-ashi» control fixedTime → (both «rav-ashi» control False ↔ ¬control ∧ fixedTime) := by
  unfold both at *
  grind

end Talmud.FixedTermAnalogy
