import VerifiedTalmud.Catalog

namespace Talmud.StoneBasket
open Catalog

/- SOURCE: Shabbat 142a:4–5.
MODELING: Separate Yohanan's fruit case from the two further answers about emptying and shaking. Wall means the stone itself supplies a missing side. -/

def caseRule (p : Person) (fruit : Prop) := p=«rabbi-yochanan-b-napacha» ∧ fruit

def empty (fruit : Prop) (soiled : Prop) := ¬fruit ∨ ¬soiled

def shake (wall : Prop) := ¬wall

theorem whyBothAnswersMatter (fruit : Prop) (soiled : Prop) (wall : Prop) : caseRule «rabbi-yochanan-b-napacha» fruit → (¬empty fruit soiled ∧ ¬shake wall ↔ soiled ∧ wall) := by
  unfold caseRule empty shake at *
  grind

theorem residualOption (fruit : Prop) (soiled : Prop) (wall : Prop) : caseRule «rabbi-yochanan-b-napacha» fruit → ¬empty fruit soiled → ¬wall → shake wall ∧ soiled := by
  unfold caseRule empty shake at *
  grind

end Talmud.StoneBasket
