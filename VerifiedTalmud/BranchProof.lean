import VerifiedTalmud.Catalog

namespace Talmud.BranchProof
open Catalog
set_option autoImplicit false

def branch (p : Person) (b s t : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (b ∧ ¬s ∧ (t → s))

theorem temple (b s t : Prop) (x : branch «rabbi-yochanan-b-napacha» b s t) : ¬t ∧ ¬(b → t) := by
  unfold branch at *
  grind

theorem limits (s t : Prop) : branch «rabbi-yochanan-b-napacha» True s t ↔ ¬s ∧ ¬t := by
  unfold branch at *
  grind

end Talmud.BranchProof
