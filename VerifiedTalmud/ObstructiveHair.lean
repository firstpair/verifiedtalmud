import VerifiedTalmud.Catalog

namespace Talmud.ObstructiveHair
open Catalog

/- SOURCE: Moed Katan 18a:11.
MODELING: Model Ammi's limitation and the equivalence invoked by Nahman bar Yitzhak. Treat this as a local permission question. -/

def narrow (p : Person) (obstructs : Prop) (allowed : Prop) := p=«rabbi-ammi» ∧ (allowed ↔ obstructs)

def personal (p : Person) (obstructs : Prop) (equivalent : Prop) (allowed : Prop) := p=«rav-nahman-b-yitzhak» ∧ (allowed ↔ obstructs ∨ equivalent)

theorem whenEquivalenceIsNeeded (obstructs : Prop) (equivalent : Prop) (allowed : Prop) : personal «rav-nahman-b-yitzhak» obstructs equivalent allowed ∧ ¬narrow «rabbi-ammi» obstructs allowed ↔ equivalent ∧ ¬obstructs ∧ allowed := by
  unfold narrow personal at *
  grind

theorem compatibleRefusal (obstructs : Prop) (equivalent : Prop) : narrow «rabbi-ammi» obstructs False ∧ personal «rav-nahman-b-yitzhak» obstructs equivalent False ↔ ¬obstructs ∧ ¬equivalent := by
  unfold narrow personal at *
  grind

end Talmud.ObstructiveHair
