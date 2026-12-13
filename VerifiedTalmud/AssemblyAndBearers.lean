import VerifiedTalmud.Catalog

namespace Talmud.AssemblyAndBearers
open Catalog

/- SOURCE: Chagigah 3a:16–17.
MODELING: Compare the first two stated purposes of assembly with Eleazar ben Azarya's additional reward for bringing children. Track reasons offered, not exemptions from attendance. -/

def direct (learns : Prop) (hears : Prop) := learns ∨ hears

def full (p : Person) (learns : Prop) (hears : Prop) (bringsChildren : Prop) := p=«rabbi-elazar-b-azaryah» ∧ (learns ∨ hears ∨ bringsChildren)

theorem additionalReason (learns : Prop) (hears : Prop) (bringsChildren : Prop) : full «rabbi-elazar-b-azaryah» learns hears bringsChildren ∧ ¬direct learns hears ↔ bringsChildren ∧ ¬learns ∧ ¬hears := by
  unfold direct full at *
  grind

theorem inferenceFromPurpose (bringsChildren : Prop) : bringsChildren → full «rabbi-elazar-b-azaryah» False False bringsChildren ∧ full «rabbi-elazar-b-azaryah» True True bringsChildren := by
  unfold full at *
  grind

end Talmud.AssemblyAndBearers
