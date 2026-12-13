import VerifiedTalmud.Catalog

namespace Talmud.BeitarBlessing
open Catalog

/- SOURCE: Bava Batra 121b:3.
MODELING: Mattana’s distinct grounds for the paired blessing. Track whether each phrase has its reported warrant, not a normative liturgical requirement. -/

def both (p : Person) (preserved : Prop) (burial : Prop) := p=«rav-matenah» ∧ preserved ∧ burial

theorem delayedPermission (preserved : Prop) (burial : Prop) : preserved → (both «rav-matenah» preserved burial ↔ burial) := by
  unfold both at *
  grind

theorem partialGround (preserved : Prop) (burial : Prop) : (preserved ∨ burial) ∧ ¬both «rav-matenah» preserved burial ↔ (preserved ↔ ¬burial) := by
  unfold both at *
  grind

end Talmud.BeitarBlessing
