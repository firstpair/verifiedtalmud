import VerifiedTalmud.Catalog

namespace Talmud.ConvertParents
open Catalog
set_option autoImplicit false

def eligibility (p : Person) (f : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬f ∨ p=«rabbi-yose-b-chalafta»

theorem split (f : Prop) : (eligibility «rabbi-yose-b-chalafta» f ∧ ¬eligibility «rabbi-yehudah-b-ilai» f) ↔ f := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold eligibility at *
  grind

theorem intermediate (f m : Prop) : ((eligibility «rabbi-yehudah-b-ilai» f ↔ ¬(f ∧ m)) ∧ ¬(eligibility «rabbi-yose-b-chalafta» f ↔ ¬(f ∧ m))) ↔ f ∧ m := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold eligibility at *
  grind

end Talmud.ConvertParents
