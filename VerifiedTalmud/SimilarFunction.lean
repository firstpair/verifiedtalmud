import VerifiedTalmud.Catalog

namespace Talmud.SimilarFunction
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 17:5:1.
MODELING: Start with a movable utensil. A fragment may serve its former kind of work or another use. Compare the anonymous permission for any use with Judah’s requirement of a use resembling the original. -/

def move (p : Option Person) (similar other : Prop) :=
  similar ∨ (p=none ∧ other)

theorem split (s o : Prop) :
    (move none s o ∧ ¬move (some «rabbi-yehudah-b-ilai») s o) ↔ o ∧ ¬s := by
  unfold move
  grind

theorem upgrade (s o : Prop) :
    (move none s o ∧ ¬move (some «rabbi-yehudah-b-ilai») s o) ↔
    ((move none s o ↔ move none True o) ∧
    ¬(move (some «rabbi-yehudah-b-ilai») s o ↔ move (some «rabbi-yehudah-b-ilai») True o)) := by
  unfold move
  grind

theorem notRecoverable :
    ¬∃ f : Prop → Prop, ∀ s o, f (move none s o) ↔ move (some «rabbi-yehudah-b-ilai») s o := by
  rintro ⟨f,h⟩
  have a := h True False
  have b := h False True
  simp [move] at a b
  contradiction

end Talmud.SimilarFunction
