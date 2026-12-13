import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 5:3:8. Levi's two origins of liens and Abba's objection, separating dowry from maintenance.
MODEL: Collection from encumbered property only.
-/
namespace Talmud.LienOrigin
open Catalog

def collect (v : Person) (father dowry : Prop) :=
  dowry ∧ (v = «levi» ∨ ¬ father)

theorem split (f d : Prop) :
    (collect «levi» f d ∧ ¬ collect «rabbi-abba» f d) ↔ d ∧ f := by
  simp [collect, «levi», «rabbi-abba»]; grind

theorem challenge (v : Person) (h : ∀ d, ¬ collect v True d) (f d : Prop) :
    collect v f d ↔ collect «rabbi-abba» f d := by
  have x := h True
  simp [collect] at x
  simp [collect, x]
  simp [«rabbi-abba», «levi»]

end Talmud.LienOrigin
