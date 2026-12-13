import VerifiedTalmud.Catalog

namespace Talmud.BedriddenGift
open Catalog

/- SOURCE: Jerusalem Talmud Peah 3:7:10.
MODELING: Rav’s same-illness condition fixed. Compare sufficiency of an undirected half-share with a requirement of directional specification. Hold field and recipients identified. -/

def lenient (p : Person) (died : Prop) (half : Prop) (specified : Prop) := p=rav ∧ died ∧ (half ∨ specified)

def strict (died : Prop) (specified : Prop) := died ∧ specified

theorem undividedCase (died : Prop) (half : Prop) (specified : Prop) : lenient rav died half specified ∧ ¬strict died specified ↔ died ∧ half ∧ ¬specified := by
  unfold lenient strict at *
  grind

theorem recoveryDecisive (died : Prop) : ¬died → ¬lenient rav died True True ∧ ¬strict died True := by
  unfold lenient strict at *
  grind

end Talmud.BedriddenGift
