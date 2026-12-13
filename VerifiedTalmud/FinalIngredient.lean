import VerifiedTalmud.Catalog

namespace Talmud.FinalIngredient
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 5:11:3.
MODELING: Compare the last-ingredient rule associated with Eliezer with Ammi’s order-independent report of Yohanan. Taste is tested after setting aside the permitted component. -/

def finalRule (p : Person) (forbiddenLast : Prop) := p=Person.eliezer ∧ forbiddenLast

def tasteRule (p : Person) (taste : Prop) := p=«rabbi-yochanan-b-napacha» ∧ taste

theorem twoDirections (forbiddenLast : Prop) (taste : Prop) : ¬(finalRule Person.eliezer forbiddenLast ↔ tasteRule «rabbi-yochanan-b-napacha» taste) ↔ (forbiddenLast ↔ ¬taste) := by
  unfold finalRule tasteRule at *
  grind

theorem onlyOneOrder (forbiddenLast : Prop) (taste : Prop) : (finalRule Person.eliezer forbiddenLast ↔ tasteRule «rabbi-yochanan-b-napacha» taste) ↔ ¬(finalRule Person.eliezer (¬forbiddenLast) ↔ tasteRule «rabbi-yochanan-b-napacha» taste) := by
  unfold finalRule tasteRule at *
  grind

end Talmud.FinalIngredient
