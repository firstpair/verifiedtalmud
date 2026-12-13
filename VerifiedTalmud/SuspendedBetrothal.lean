import VerifiedTalmud.Catalog

namespace Talmud.SuspendedBetrothal
open Catalog

/- SOURCE: Yevamot 109b:11–13.
MODELING: Compare the condition attributed to Rav with Rav Sheshet's proposed automatic maturation reading. Treat renewal as the further event disputed after majority. -/

def additional (p : Person) (adult : Prop) (renewed : Prop) (effective : Prop) := p=rav ∧ (effective ↔ adult ∧ renewed)

def automatic (p : Person) (adult : Prop) (effective : Prop) := p=«rav-sheshet» ∧ (effective ↔ adult)

theorem distinguishingCase (adult : Prop) (renewed : Prop) (effective : Prop) : ¬(additional rav adult renewed effective ↔ automatic «rav-sheshet» adult effective) ↔ adult ∧ ¬renewed := by
  unfold additional automatic at *
  grind

theorem jointEffectiveness (adult : Prop) (renewed : Prop) (effective : Prop) : effective → (additional rav adult renewed effective ∧ automatic «rav-sheshet» adult effective ↔ adult ∧ renewed) := by
  unfold additional automatic at *
  grind

end Talmud.SuspendedBetrothal
