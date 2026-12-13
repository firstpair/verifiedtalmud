import VerifiedTalmud.Catalog

namespace Talmud.TerumaElimination
open Catalog
set_option autoImplicit false

def candidate (p : Person) (e n : Prop) := (p=«rabbi-yehudah-b-ilai» ∧ ¬e) ∨ (p=«rabbi-yose-b-chalafta» ∧ e ∧ ¬n)

theorem exclude : ¬candidate «rabbi-yehudah-b-ilai» True True ∧ ¬candidate «rabbi-yose-b-chalafta» True True := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold candidate at *
  grind

theorem whyNovel : candidate «rabbi-yose-b-chalafta» True False ∧ ¬candidate «rabbi-yehudah-b-ilai» True False := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold candidate at *
  grind

end Talmud.TerumaElimination
