import VerifiedTalmud.Catalog

namespace Talmud.MudSeal
open Catalog

/- SOURCE: Taanit 6b:8.
MODELING: Abbahu’s two rainfall tests and Hisda’s inference. No soil model linking penetration depth to sealing mud is presumed. -/

def first (p : Person) (depth : Nat) := p=«rabbi-abahu» ∧ depth≥1

def second (p : Person) (canSeal : Prop) := p=«rabbi-abahu» ∧ canSeal

def effect (p : Person) (canSeal : Prop) (closed : Prop) := p=«rav-chisda» ∧ (canSeal → ¬closed)

theorem inferenceFromSecond (canSeal : Prop) (closed : Prop) : second «rabbi-abahu» canSeal → effect «rav-chisda» canSeal closed → ¬closed := by
  unfold second effect at *
  grind

theorem firstAloneInsufficient (depth : Nat) (canSeal : Prop) (closed : Prop) : first «rabbi-abahu» depth → closed → (effect «rav-chisda» canSeal closed ↔ ¬second «rabbi-abahu» canSeal) := by
  unfold first second effect at *
  grind

end Talmud.MudSeal
