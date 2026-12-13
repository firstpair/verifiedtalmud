import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 10:3:2. Different reports of Yohanan and the conditional stated by Resh Lakish.
MODEL: Distinguish dipping lettuce from performing a dipping of any kind. Each occasion may include another vegetable instead.
-/
namespace Talmud.DippingCounts
open Catalog

def conditional (v : Person) (first second : Prop) :=
  v = «rabbi-shimon-b-lakish» ∧ (¬ first → second)

def both (v : Person) (first second : Prop) :=
  v = «rabbi-yochanan-b-napacha» ∧ first ∧ second

theorem separates (f s : Prop) :
    (conditional «rabbi-shimon-b-lakish» f s ∧ ¬ both «rabbi-yochanan-b-napacha» f s) ↔
      (f ∧ ¬ s) ∨ (¬ f ∧ s) := by
  simp [conditional,both]; grind

theorem otherVegetable (f s : Prop) (h : ¬ f) :
    ((f ∨ True) ∧ s ∧ conditional «rabbi-shimon-b-lakish» f s ∧
      ¬ both «rabbi-yochanan-b-napacha» f s) ↔ s := by
  simp [conditional,both,h]

end Talmud.DippingCounts
