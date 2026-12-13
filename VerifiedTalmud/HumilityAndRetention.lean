import VerifiedTalmud.Catalog

namespace Talmud.HumilityAndRetention
open Catalog

/- SOURCE: Taanit 7a:15–16.
MODELING: Use the humility consequence of the water and vessel analogies in Rabbi Oshaya's exposition. Distinguish initial study from retention by assuming only that retention presupposes study. -/

def condition (p : Person) (lowly : Prop) (retained : Prop) := p=«rabbi-oshaya» ∧ (retained → lowly)

def study (retained : Prop) (learned : Prop) := retained → learned

theorem insufficientStudy (lowly : Prop) (retained : Prop) (learned : Prop) : condition «rabbi-oshaya» lowly retained → learned → ¬lowly → ¬retained ∧ ¬(learned → retained) := by
  unfold condition at *
  grind

theorem noConverse (lowly : Prop) (learned : Prop) : (condition «rabbi-oshaya» lowly True ∧ study True learned ∧ condition «rabbi-oshaya» lowly False ∧ study False learned) ↔ lowly ∧ learned := by
  unfold condition study at *
  grind

end Talmud.HumilityAndRetention
