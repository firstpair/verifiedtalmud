import VerifiedTalmud.Catalog

namespace Talmud.ExilePurpose
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 12:3:9.
MODELING: Use the answer to Lakish about exile for learning versus teaching. Isolate only the claimed merit from travel for instruction of others. -/

def challenge (p : Person) (traveled : Prop) (credit : Prop) := p=«rabbi-shimon-b-lakish» ∧ (traveled → credit)

def reply (traveled : Prop) (teaching : Prop) (credit : Prop) := credit ↔ traveled ∧ teaching

theorem distinction (traveled : Prop) (teaching : Prop) (credit : Prop) : reply traveled teaching credit → (¬challenge «rabbi-shimon-b-lakish» traveled credit ↔ traveled ∧ ¬teaching) := by
  unfold challenge reply at *
  grind

theorem identifyingPurpose (traveled : Prop) (teaching : Prop) (credit : Prop) : reply traveled teaching credit → traveled → (credit ↔ teaching) := by
  unfold reply at *
  grind

end Talmud.ExilePurpose
