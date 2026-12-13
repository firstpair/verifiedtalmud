import VerifiedTalmud.Catalog

namespace Talmud.TeacherTravel
open Catalog
set_option autoImplicit false

def study (p : Person) (l a : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬l ∧ a ∨ p=«rabbi-yose-b-chalafta» ∧ a

theorem gap (l a : Prop) : (study «rabbi-yose-b-chalafta» l a ∧ ¬study «rabbi-yehudah-b-ilai» l a) ↔ a ∧ l := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold study at *
  grind

theorem locally (a : Prop) : (study «rabbi-yehudah-b-ilai» False a ↔ study «rabbi-yose-b-chalafta» False a) ∧ (study «rabbi-yose-b-chalafta» True a ↔ study «rabbi-yehudah-b-ilai» False a) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold study at *
  grind

end Talmud.TeacherTravel
