import VerifiedTalmud.Catalog

namespace Talmud.PledgeOath
open Catalog
set_option autoImplicit false

def admitsPart (p : Person) (l x v : Nat) := p=«shmuel-(amora)» ∧ 0<l-v ∧ l-v<l-x

theorem interval (l x v : Nat) : admitsPart «shmuel-(amora)» l x v ↔ x<v ∧ v<l := by
  unfold admitsPart at *
  grind

theorem unique (v : Nat) : admitsPart «shmuel-(amora)» 4 2 v ↔ v=3 := by
  unfold admitsPart at *
  grind

end Talmud.PledgeOath
