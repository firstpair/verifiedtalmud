import VerifiedTalmud.Catalog

namespace Talmud.ReturnToMe
open Catalog

/- SOURCE: Bava Batra 137b:8–9.
MODELING: Rav Ashi distinguishes return of the ox from return to the donor for use. Assume that consecration prevents the donor's use. Separate the reported broad answer from the wording-sensitive analysis. -/

def fulfilled (p : Person) (delivered : Prop) (usable : Prop) (personal : Prop) := p=«rav-ashi» ∧ delivered ∧ (personal → usable)

def broad (p : Person) (delivered : Prop) := p=«rav-nachman-b-yaakov» ∧ delivered

theorem divergenceFromPhysicalReturn (delivered : Prop) (usable : Prop) (personal : Prop) : (broad «rav-nachman-b-yaakov» delivered ∧ ¬fulfilled «rav-ashi» delivered usable personal) ↔ delivered ∧ personal ∧ ¬usable := by
  unfold fulfilled broad at *
  grind

theorem effectOfConsecration (delivered : Prop) (usable : Prop) (personal : Prop) (consecrated : Prop) : (consecrated → ¬usable) → consecrated → delivered → (fulfilled «rav-ashi» delivered usable personal ↔ ¬personal) := by
  unfold fulfilled at *
  grind

end Talmud.ReturnToMe
