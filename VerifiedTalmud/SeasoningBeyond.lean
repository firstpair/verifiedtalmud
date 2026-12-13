import VerifiedTalmud.Catalog

namespace Talmud.SeasoningBeyond
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 1:3:13.
MODELING: Compare the two reports in Yohanan’s name on seasoning by grapes beyond two hundred. Treat drying and cooking as independent conditions. -/

def raisins (p : Person) (ratio : Nat) (dried : Prop) := p=«rabbi-yochanan-b-napacha» ∧ 200<ratio ∧ dried

def heated (p : Person) (ratio : Nat) (cooked : Prop) := p=«rabbi-yochanan-b-napacha» ∧ 200<ratio ∧ cooked

theorem disputedPreparations (ratio : Nat) (dried : Prop) (cooked : Prop) : ¬(raisins «rabbi-yochanan-b-napacha» ratio dried ↔ heated «rabbi-yochanan-b-napacha» ratio cooked) ↔ 200<ratio ∧ ¬(dried ↔ cooked) := by
  unfold raisins heated at *
  grind

theorem jointReach (ratio : Nat) (dried : Prop) (cooked : Prop) : raisins «rabbi-yochanan-b-napacha» ratio dried ∧ heated «rabbi-yochanan-b-napacha» ratio cooked ↔ 201≤ratio ∧ dried ∧ cooked := by
  unfold raisins heated at *
  grind

end Talmud.SeasoningBeyond
