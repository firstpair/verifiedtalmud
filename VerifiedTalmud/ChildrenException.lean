import VerifiedTalmud.Catalog

namespace Talmud.ChildrenException
open Catalog
set_option autoImplicit false

def bond (p : Person) (b c d : Prop) := p=«rebbi-mattaniah» ∧ (b ∧ d ∧ ¬c)

theorem caseSplit (b d : Prop) : (bond «rebbi-mattaniah» b False d ∧ ¬ bond «rebbi-mattaniah» b True d) ↔ b ∧ d := by
  unfold bond at *
  grind

theorem prior (b c : Prop) : (bond «rebbi-mattaniah» b c True ↔ bond «rebbi-mattaniah» b c False) ↔ ¬b ∨ c := by
  unfold bond at *
  grind

end Talmud.ChildrenException
