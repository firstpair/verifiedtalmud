import VerifiedTalmud.Catalog

namespace Talmud.DirectionOfMovement
open Catalog

/- SOURCE: Shabbat 83a:5.
MODELING: In Ashi's reconstruction distinguish the idol from its accessories and the direction of motion. Restrict to the object and accessory clauses. -/

def ordinary (p : Person) (object : Prop) (accessory : Prop) (movedByOther : Prop) := p=«rav-ashi» ∧ object ∧ ¬accessory ∧ movedByOther

def akivaRule (p : Person) (object : Prop) (accessory : Prop) := p=Person.akiva ∧ object ∧ ¬accessory

theorem actualDisagreement (object : Prop) (accessory : Prop) (movedByOther : Prop) : akivaRule Person.akiva object accessory ∧ ¬ordinary «rav-ashi» object accessory movedByOther ↔ object ∧ ¬accessory ∧ ¬movedByOther := by
  unfold ordinary akivaRule at *
  grind

theorem accessoryInvariant (object : Prop) (accessory : Prop) : accessory → ¬akivaRule Person.akiva object accessory ∧ ¬ordinary «rav-ashi» object accessory True ∧ ¬ordinary «rav-ashi» object accessory False := by
  unfold ordinary akivaRule at *
  grind

end Talmud.DirectionOfMovement
