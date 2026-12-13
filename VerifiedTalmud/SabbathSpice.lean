import VerifiedTalmud.Catalog

namespace Talmud.SabbathSpice
open Catalog

/- SOURCE: Shabbat 119a:8.
MODELING: Test Joshua ben Hananiah’s reply for two recipients of the same spice. Leave the Hebrew Sabbath wordplay open. -/

def paired (p : Person) (firstKeeps : Prop) (secondKeeps : Prop) (firstEffect : Prop) (secondEffect : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (firstKeeps ↔ firstEffect) ∧ (secondKeeps ↔ secondEffect)

theorem distinctResults (firstKeeps : Prop) (secondKeeps : Prop) (firstEffect : Prop) (secondEffect : Prop) : paired «rabbi-yehoshua-b-hananyah» firstKeeps secondKeeps firstEffect secondEffect → ((firstEffect ↔ secondEffect) ↔ (firstKeeps ↔ secondKeeps)) := by
  unfold paired at *
  grind

theorem nontransferability (firstEffect : Prop) (secondEffect : Prop) : paired «rabbi-yehoshua-b-hananyah» True False firstEffect secondEffect → firstEffect ∧ ¬secondEffect := by
  unfold paired at *
  grind

end Talmud.SabbathSpice
