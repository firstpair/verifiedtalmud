import VerifiedTalmud.Catalog

namespace Talmud.EdibilityWindow
open Catalog

/- SOURCE: Chullin 71a:18–21.
MODELING: Yohanan and bar Padda differ over severe impurity when material remains edible for a dog alone. Treat suitability for humans and dogs as separate tests. -/

def edibilityWindow (p : Person) (severe : Prop) (human : Prop) (dog : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (dog)) ∨ (p=«bar-padda» ∧ ((severe ∧ human) ∨ (¬severe ∧ dog)))

theorem contrast (severe : Prop) (human : Prop) (dog : Prop) : edibilityWindow «rabbi-yochanan-b-napacha» severe human dog ∧ ¬edibilityWindow «bar-padda» severe human dog ↔ severe ∧ dog ∧ ¬human := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «bar-padda» := by decide
  unfold edibilityWindow; grind

theorem intersection (severe : Prop) (human : Prop) (dog : Prop) : (human → dog) → edibilityWindow «bar-padda» severe human dog → edibilityWindow «rabbi-yochanan-b-napacha» severe human dog := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «bar-padda» := by decide
  unfold edibilityWindow; grind

end Talmud.EdibilityWindow
