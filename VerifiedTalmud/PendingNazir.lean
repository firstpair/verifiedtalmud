import VerifiedTalmud.Catalog

namespace Talmud.PendingNazir
open Catalog

/- SOURCE: Nazir 16b:5–6.
MODELING: Compare practical effect of an initial declaration made in a cemetery. Renewed means validly repeated on reaching purity. Pending status itself is distinct from present observance. -/

def pending (p : Person) (pure : Prop) (active : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (active ↔ pure)

def fresh (p : Person) (pure : Prop) (renewed : Prop) (active : Prop) := p=«rabbi-shimon-b-lakish» ∧ (active ↔ pure ∧ renewed)

theorem pointOfDivergence (pure : Prop) (renewed : Prop) (active : Prop) : ¬(pending «rabbi-yochanan-b-napacha» pure active ↔ fresh «rabbi-shimon-b-lakish» pure renewed active) ↔ pure ∧ ¬renewed := by
  unfold pending fresh at *
  grind

theorem beforePurification (pure : Prop) (renewed : Prop) (active : Prop) : ¬pure → (pending «rabbi-yochanan-b-napacha» pure active ∧ fresh «rabbi-shimon-b-lakish» pure renewed active ↔ ¬active) := by
  unfold pending fresh at *
  grind

end Talmud.PendingNazir
