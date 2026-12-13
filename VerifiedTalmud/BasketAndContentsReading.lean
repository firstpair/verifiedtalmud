import VerifiedTalmud.Catalog

namespace Talmud.BasketAndContentsReading
open Catalog

/- SOURCE: Shabbat 91b:8.
MODELING: Contrast Yohanan's whole-basket requirement with Hizkiya's mustard exception. Enough means sufficient contents outside for the independent contents test. The produce cases are restricted to the examples discussed. -/

def strict (p : Person) (whole : Prop) := p=«rabbi-yochanan-b-napacha» ∧ whole

def separateTest (whole : Prop) (mustard : Prop) (enough : Prop) := whole ∨ (mustard ∧ enough)

theorem exactException (whole : Prop) (mustard : Prop) (enough : Prop) : separateTest whole mustard enough ∧ ¬strict «rabbi-yochanan-b-napacha» whole ↔ ¬whole ∧ mustard ∧ enough := by
  unfold strict separateTest at *
  grind

theorem movingRemainingContents (whole : Prop) (mustard : Prop) : ¬(separateTest whole mustard False ↔ separateTest whole mustard True) ↔ mustard ∧ ¬strict «rabbi-yochanan-b-napacha» whole := by
  unfold strict separateTest at *
  grind

end Talmud.BasketAndContentsReading
