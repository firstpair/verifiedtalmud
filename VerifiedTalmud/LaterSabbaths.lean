import VerifiedTalmud.Catalog

namespace Talmud.LaterSabbaths
open Catalog
set_option autoImplicit false

def rule (p : Person) (a b : Prop) := p=«rabbi-yehudah-b-ilai» ∧ a ∧ ¬b ∨ p=«rabbi-yose-b-chalafta» ∧ (a → b)

theorem exclusive (a b : Prop) : rule «rabbi-yehudah-b-ilai» a b ↔ ¬rule «rabbi-yose-b-chalafta» a b := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold rule at *
  grind

theorem limit (b : Prop) : (rule «rabbi-yose-b-chalafta» False b ∧ ¬rule «rabbi-yehudah-b-ilai» False b) ∧ (rule «rabbi-yose-b-chalafta» True b ↔ b) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold rule at *
  grind

end Talmud.LaterSabbaths
