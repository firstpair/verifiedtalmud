import VerifiedTalmud.Catalog

namespace Talmud.FruitWashing
open Catalog

/- SOURCE: Chagigah 18b:11.
MODELING: Shimi bar Ashi distinguishes eating ordinary bread from eating fruit. Test whether eating undifferentiated ordinary food necessarily requires washing. Hold other ritual concerns absent. -/

def fruitWashing (p : Person) (bread : Prop) (fruit : Prop) (wash : Prop) := p=«rav-shimi-b-ashi» ∧ ((bread → wash) ∧ (fruit ∧ ¬bread → ¬wash))

theorem criterion (bread : Prop) (wash : Prop) (b : bread) : fruitWashing «rav-shimi-b-ashi» bread True wash ↔ fruitWashing «rav-shimi-b-ashi» bread False wash := by
  unfold fruitWashing at *
  grind

theorem consequence (bread : Prop) (fruit : Prop) : (bread ∨ fruit) ∧ fruitWashing «rav-shimi-b-ashi» bread fruit False ↔ fruit ∧ ¬bread := by
  unfold fruitWashing at *
  grind

end Talmud.FruitWashing
