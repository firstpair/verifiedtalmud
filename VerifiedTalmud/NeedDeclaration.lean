import VerifiedTalmud.Catalog

namespace Talmud.NeedDeclaration
open Catalog
set_option autoImplicit false

def rule (p : Person) (o r : Prop) := p=«mar-zutra» ∧ (o ∨ r)

theorem request (o : Prop) : (rule «mar-zutra» o True ∧ ¬rule «mar-zutra» o False) ↔ ¬o := by
  unfold rule at *
  grind

theorem closure (r : Prop) : (rule «mar-zutra» True r ∧ ¬rule «mar-zutra» False r) ↔ ¬r := by
  unfold rule at *
  grind

end Talmud.NeedDeclaration
