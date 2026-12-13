import VerifiedTalmud.Catalog

namespace Talmud.SaltAllowance
open Catalog
set_option autoImplicit false

def salt (p : Person) (s e c : Prop) := p=«shmuel-(amora)» ∧ (c ↔ (s ∧ e))

theorem meal (s c : Prop) (h : salt «shmuel-(amora)» s True c) : (¬c ↔ ¬s) ∧ (c → s) := by
  unfold salt at *
  grind

theorem contrast (s e : Prop) : salt «shmuel-(amora)» s e True ∧ salt «shmuel-(amora)» False e False ↔ s ∧ e := by
  unfold salt at *
  grind

end Talmud.SaltAllowance
