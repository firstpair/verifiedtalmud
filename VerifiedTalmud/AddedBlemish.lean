import VerifiedTalmud.Catalog

namespace Talmud.AddedBlemish
open Catalog
set_option autoImplicit false

def barred (p : Person) (v s : Prop) := p=«shimon-bar-yochai» ∧ ((v → s) ∨ ¬v)

theorem gap (s : Prop) : (barred «shimon-bar-yochai» False s ∧ ¬ barred «shimon-bar-yochai» True s) ↔ ¬s := by
  unfold barred at *
  grind

theorem persistent (s t : Prop) (a : s) (b : ¬t) : barred «shimon-bar-yochai» True s ∧ ¬ barred «shimon-bar-yochai» True t ∧ barred «shimon-bar-yochai» False t := by
  unfold barred at *
  grind

end Talmud.AddedBlemish
