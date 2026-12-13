import VerifiedTalmud.Catalog

namespace Talmud.GardenInstruction
open Catalog

/- SOURCE: Jerusalem Talmud Demai 5:6:1–3.
MODELING: Compare the farmer’s own produce with Jonah’s extension to outside gardens under common instructions. For several batches assume each must share this relationship with the seller. -/

def pooled (p : Person) (own instructed : Prop) := own ∨ (p=«rabbi-yonah» ∧ instructed)

theorem gap (o i : Prop) : pooled «rabbi-yonah» o i ∧ ¬o ↔ i ∧ ¬o := by
  unfold pooled at *
  grind

theorem pair (a b x y : Prop) : ¬(pooled «rabbi-yonah» a x ∧ pooled «rabbi-yonah» b y) ↔ (¬a ∧ ¬x) ∨ (¬b ∧ ¬y) := by
  unfold pooled at *
  grind

end Talmud.GardenInstruction
