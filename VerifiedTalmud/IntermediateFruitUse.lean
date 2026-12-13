import VerifiedTalmud.Catalog

namespace Talmud.IntermediateFruitUse
open Catalog

/- SOURCE: Shabbat 143b:5–6.
MODELING: For the baraita's olives and grapes versus berries and pomegranates, test the disputed permission for liquid emerging unaided. No designated use is modeled by two false markers. Use the listed cases only. -/

def permitted (p : Person) (intermediate : Prop) (food : Prop) (beverage : Prop) := p=«rabbi-yehudah-b-ilai» ∧ intermediate ∧ food ∧ ¬beverage

def undesignated (food : Prop) (beverage : Prop) := ¬food ∧ ¬beverage

theorem choiceOfPurpose (intermediate : Prop) (food : Prop) (beverage : Prop) : intermediate → ¬(food ∧ beverage) → (¬permitted «rabbi-yehudah-b-ilai» intermediate food beverage ↔ beverage ∨ undesignated food beverage) := by
  unfold permitted undesignated at *
  grind

theorem limitsOfChangingPurpose (intermediate : Prop) : permitted «rabbi-yehudah-b-ilai» intermediate True False ∧ ¬permitted «rabbi-yehudah-b-ilai» intermediate False True ↔ intermediate := by
  unfold permitted at *
  grind

end Talmud.IntermediateFruitUse
