import VerifiedTalmud.Catalog

namespace Talmud.MarriedTrigger
open Catalog
set_option autoImplicit false

def annul (p : Person) (m e : Prop) := p=«rabbi-yishmael-b-elisha» ∧ e ∨ p=«rabbi-akiva» ∧ m

theorem marry (m e : Prop) : (annul «rabbi-yishmael-b-elisha» m e ∧ ¬annul «rabbi-akiva» m e) ↔ ¬m ∧ e := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold annul at *
  grind

theorem reverse (m e : Prop) (h : annul «rabbi-yishmael-b-elisha» m e) (k : ¬annul «rabbi-akiva» m e) : annul «rabbi-akiva» e m ∧ ¬annul «rabbi-yishmael-b-elisha» e m := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold annul at *
  grind

end Talmud.MarriedTrigger
