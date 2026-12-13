import VerifiedTalmud.Catalog

namespace Talmud.AppleAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:3:1–2.
MODELING: Model the limitation of the apple comparison reported in the name of Yose ben Hanina. A disputed juice case can expose a difference in opinions while a solid-substance case cannot. -/

def permitted (reporter : Person) (juice yoseView : Prop) :=
 reporter=«rabbi-yose-b-chanina» ∧ (¬juice ∨ yoseView)

theorem gap (j a b : Prop) : permitted «rabbi-yose-b-chanina» j a ∧ ¬permitted «rabbi-yose-b-chanina» j b ↔ j ∧ a ∧ ¬b := by
  unfold permitted at *
  grind

theorem both (j : Prop) : (∀ y, permitted «rabbi-yose-b-chanina» j y) ↔ ¬j := by
  unfold permitted
  constructor
  · intro h; specialize h False; grind
  · grind

end Talmud.AppleAnalogy
