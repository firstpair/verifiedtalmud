import VerifiedTalmud.Catalog

namespace Talmud.BerryContrasts
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 6:2:5.
MODELING: Use the two explicit cases. The closing attribution reads Yose in Hebrew but Judah in English, so leave it aside. -/

def cases (p : Person) (azaryah : Nat) (sages : Nat) (single : Prop) := p=«rabbi-elazar-b-azaryah» ∧ azaryah=1 ∧ ((single ∧ sages=0) ∨ (¬single ∧ sages=2))

theorem rankingReversal (azaryah : Nat) (sages : Nat) (single : Prop) : cases «rabbi-elazar-b-azaryah» azaryah sages single → (sages<azaryah ↔ single) := by
  unfold cases at *
  grind

theorem absoluteDistance (azaryah : Nat) (sages : Nat) (single : Prop) : cases «rabbi-elazar-b-azaryah» azaryah sages single → (azaryah+1=sages ∨ sages+1=azaryah) := by
  unfold cases at *
  grind

end Talmud.BerryContrasts
