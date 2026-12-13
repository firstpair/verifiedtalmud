import VerifiedTalmud.Catalog

namespace Talmud.AhazStudyChain
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 10:2:6.
MODELING: Isolate the chain ascribed to Ahaz, without endorsing its premises. Read each dependency as necessary only. -/

def chain (p : Person) (pupils : Prop) (adults : Prop) (sages : Prop) (prophets : Prop) (spirit : Prop) (schools : Prop) := p=«ahaz» ∧ (¬pupils → ¬adults) ∧ (¬adults → ¬sages) ∧ (¬sages → ¬prophets) ∧ (¬prophets → ¬spirit) ∧ (¬spirit → ¬schools)

theorem propagation (pupils : Prop) (adults : Prop) (sages : Prop) (prophets : Prop) (spirit : Prop) (schools : Prop) : chain «ahaz» pupils adults sages prophets spirit schools → ¬pupils → ¬schools := by
  unfold chain at *
  grind

theorem survivalDoesNotSuffice (prophets : Prop) (spirit : Prop) (schools : Prop) : chain «ahaz» True True False prophets spirit schools ↔ ¬prophets ∧ ¬spirit ∧ ¬schools := by
  unfold chain at *
  grind

end Talmud.AhazStudyChain
