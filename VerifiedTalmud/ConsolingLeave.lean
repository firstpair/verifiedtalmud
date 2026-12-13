import VerifiedTalmud.Catalog

namespace Talmud.ConsolingLeave
open Catalog
set_option autoImplicit false

def topic (p : Person) (c t d : Prop) := p=«rebbi-yudan-b-rebbi-aivu» ∧ ((c → t) ∧ (t → d))

theorem support (c t d : Prop) (x : topic «rebbi-yudan-b-rebbi-aivu» c t d) (y : c) : d ∧ t := by
  unfold topic at *
  grind

theorem other : topic «rebbi-yudan-b-rebbi-aivu» False True True ∧ topic «rebbi-yudan-b-rebbi-aivu» True True True := by
  unfold topic at *
  grind

end Talmud.ConsolingLeave
