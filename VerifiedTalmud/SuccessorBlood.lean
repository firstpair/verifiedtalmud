import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 4:3:4. The question about the fistful is used to infer Joshua ben Levi's view of the blood.
MODEL: Test the text's inference under an explicit bridge from lack of a possessive to transferability.
-/
namespace Talmud.SuccessorBlood
open Catalog

def reading (v : Person) (possessive transferable : Prop) :=
  (v = «rabbi-yehoshua-b-levi» ∧ (¬ possessive → transferable)) ∨
  (v = «rabbi-shimon-b-lakish» ∧ ¬ transferable)

theorem conflict (p t : Prop) :
    reading «rabbi-yehoshua-b-levi» p t ∧ reading «rabbi-shimon-b-lakish» p t ↔ p ∧ ¬ t := by
  simp [reading, «rabbi-yehoshua-b-levi», «rabbi-shimon-b-lakish»]
  grind

theorem openFist (t : Prop) : reading «rabbi-yehoshua-b-levi» True t ∧
    reading «rabbi-yehoshua-b-levi» True (¬ t) := by
  simp [reading]

end Talmud.SuccessorBlood
