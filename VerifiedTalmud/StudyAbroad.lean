import VerifiedTalmud.Catalog

namespace Talmud.StudyAbroad
open Catalog
set_option autoImplicit false

def study (p : Person) (l : Prop) := p=«rabbi-yose-b-chalafta» ∨ (p=«rabbi-yehudah-b-ilai» ∧ ¬l)

theorem conflict (l : Prop) : (study «rabbi-yose-b-chalafta» l ∧ ¬study «rabbi-yehudah-b-ilai» l) ↔ l := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold study at *
  grind

theorem localTeacher (l : Prop) : (study «rabbi-yehudah-b-ilai» l ↔ study «rabbi-yose-b-chalafta» l) ↔ ¬l := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold study at *
  grind

end Talmud.StudyAbroad
