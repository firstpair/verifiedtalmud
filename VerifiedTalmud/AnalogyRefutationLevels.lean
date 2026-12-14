import VerifiedTalmud.Catalog

namespace Talmud.AnalogyRefutationLevels
open Catalog
set_option autoImplicit false

def rebuts (p : Person) (a d c : Prop) := p=«rabbi-shimon-b-lakish» ∧ (d ∧ (a ∨ c))

theorem strict (d c : Prop) : (rebuts «rabbi-shimon-b-lakish» False d c → rebuts «rabbi-shimon-b-lakish» True d c) ∧ (rebuts «rabbi-shimon-b-lakish» False d c → c) := by
  unfold rebuts at *
  grind

theorem gap (d c : Prop) : (rebuts «rabbi-shimon-b-lakish» True d c ∧ ¬rebuts «rabbi-shimon-b-lakish» False d c) ↔ d ∧ ¬c := by
  unfold rebuts at *
  grind

end Talmud.AnalogyRefutationLevels
