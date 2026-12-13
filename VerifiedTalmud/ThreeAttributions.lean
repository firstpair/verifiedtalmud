import VerifiedTalmud.Catalog

namespace Talmud.ThreeAttributions
open Catalog

/- SOURCE: Sanhedrin 51a:26–27.
MODELING: Compare scope of the exceptional verse for Shimon and Ishmael against the Rabbis' married-only reading. Treat betrothal and marriage as distinct stages. -/

def threeAttributions (p : Person) (married : Prop) (betrothed : Prop) :=
 (p=«shimon-bar-yochai» ∧ (married ∨ betrothed)) ∨ (p=«rabbi-yishmael-b-elisha» ∧ (betrothed))

theorem contrast (married : Prop) (betrothed : Prop) : threeAttributions «shimon-bar-yochai» married betrothed ∧ ¬threeAttributions «rabbi-yishmael-b-elisha» married betrothed ↔ married ∧ ¬betrothed := by
  have ne : «shimon-bar-yochai» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold threeAttributions; grind

theorem intersection (married : Prop) (betrothed : Prop) : threeAttributions «shimon-bar-yochai» married betrothed ↔ married ∨ threeAttributions «rabbi-yishmael-b-elisha» married betrothed := by
  have ne : «shimon-bar-yochai» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold threeAttributions; grind

end Talmud.ThreeAttributions
