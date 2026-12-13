import VerifiedTalmud.Catalog

namespace Talmud.WallCondition
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 3:5:5.
MODELING: Zeira’s condition concerns attachment to the enclosure. Jonah’s narrower conclusion concerns redemption after the fact. Do not assume success implies prior permission. -/

def first (p : Person) (stipulated : Prop) (bound : Prop) := p=«rav-zera» ∧ (stipulated → ¬bound)

def second (p : Person) (stipulated : Prop) (attempt : Prop) (effective : Prop) := p=«rabbi-yonah» ∧ (stipulated ∧ attempt → effective)

theorem distinctConclusions (stipulated : Prop) (bound : Prop) (attempt : Prop) (effective : Prop) : stipulated → attempt → (second «rabbi-yonah» stipulated attempt effective ∧ ¬first «rav-zera» stipulated bound ↔ effective ∧ bound) := by
  unfold first second at *
  grind

theorem missingBridge (stipulated : Prop) (bound : Prop) (attempt : Prop) (effective : Prop) : stipulated → attempt → first «rav-zera» stipulated bound → ¬second «rabbi-yonah» stipulated attempt effective → ¬bound ∧ ¬effective := by
  unfold first second at *
  grind

end Talmud.WallCondition
