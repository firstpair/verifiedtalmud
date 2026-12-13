import VerifiedTalmud.Catalog

namespace Talmud.CombinedCarrying
open Catalog

/- SOURCE: Shabbat 92b:11.
MODELING: Test whether there is liability in the joint action, without allocating the mixed case to an individual. The alternative chains of transmission remain open. -/

def yehuda (p : Person) (leftAble : Prop) (rightAble : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬(leftAble ∧ rightAble)

def simeon (p : Person) (leftAble : Prop) (rightAble : Prop) := p=«shimon-bar-yochai» ∧ ¬(leftAble ↔ rightAble)

theorem twoInsufficientCarriers (leftAble : Prop) (rightAble : Prop) : yehuda «rabbi-yehudah-b-ilai» leftAble rightAble ∧ ¬simeon «shimon-bar-yochai» leftAble rightAble ↔ ¬leftAble ∧ ¬rightAble := by
  unfold yehuda simeon at *
  grind

theorem twoSufficientCarriers (leftAble : Prop) (rightAble : Prop) : ¬yehuda «rabbi-yehudah-b-ilai» leftAble rightAble ∧ ¬simeon «shimon-bar-yochai» leftAble rightAble ↔ leftAble ∧ rightAble := by
  unfold yehuda simeon at *
  grind

end Talmud.CombinedCarrying
