import VerifiedTalmud.Catalog
/-! 66a:15–16. DISPUTE The wooden leg with a receptacle for padding. The two kinds of impurity are separate tests. -/
namespace Talmud.SupportAndContact
open Catalog

inductive Test where | corpse | support deriving DecidableEq
def accepts (p : Person) (t : Test) := t = .corpse ∨ (p = «rava» ∧ t = .support)

theorem disputed (t : Test) :
    (accepts «rava» t ∧ ¬accepts «abaye» t) ↔ t = .support := by
  cases t <;> unfold accepts <;> decide

theorem agreement (t : Test) :
    (accepts «abaye» t ∧ accepts «rava» t) ↔ t = .corpse := by
  cases t <;> unfold accepts <;> decide

end Talmud.SupportAndContact
