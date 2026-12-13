import VerifiedTalmud.Catalog

namespace Talmud.DeferredBond
open Catalog
set_option autoImplicit false

def relevant (p : Person) (v f : Prop) := p=«rabbi-yishmael-b-elisha» ∧ v ∨ p=«rabbi-akiva» ∧ f

theorem same (v f : Prop) : (relevant «rabbi-yishmael-b-elisha» v f ↔ relevant «rabbi-akiva» v f) ↔ (v ↔ f) := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold relevant at *
  grind

theorem later (v f : Prop) : (relevant «rabbi-akiva» v f ∧ ¬relevant «rabbi-yishmael-b-elisha» v f) ↔ ¬v ∧ f := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold relevant at *
  grind

end Talmud.DeferredBond
