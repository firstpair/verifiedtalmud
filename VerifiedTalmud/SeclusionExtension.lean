import VerifiedTalmud.Catalog

namespace Talmud.SeclusionExtension
open Catalog

/- SOURCE: Avodah Zarah 36b:14.
MODELING: The answer limits the earlier decree reported by Rav Yehuda. Compare its scope with the later extension, without attributing school enactments to founders. -/

def earlier (p : Person) (firstGroup : Prop) := p=«rav-yehudah-b-yechezkel» ∧ firstGroup

def later (firstGroup : Prop) (additional : Prop) := firstGroup ∨ additional

theorem newDomain (firstGroup : Prop) (additional : Prop) : later firstGroup additional ∧ ¬earlier «rav-yehudah-b-yechezkel» firstGroup ↔ additional ∧ ¬firstGroup := by
  unfold earlier later at *
  grind

theorem noRedundancy (firstGroup : Prop) (additional : Prop) : ¬(firstGroup ∧ additional) → additional → later firstGroup additional ∧ ¬earlier «rav-yehudah-b-yechezkel» firstGroup := by
  unfold earlier later at *
  grind

end Talmud.SeclusionExtension
