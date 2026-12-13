import VerifiedTalmud.Catalog

namespace Talmud.EligibleAnalogy
open Catalog
set_option autoImplicit false

def transfer (p : Person) (a b : Prop) := p=«rabbi-shimon-b-lakish» ∧ (a → b) ∧ (b → a)

theorem condition (a b : Prop) (x : transfer «rabbi-shimon-b-lakish» a b) (f : Prop) : (transfer «rabbi-shimon-b-lakish» (a ∧ f) b ↔ (b → f)) := by
  unfold transfer at *
  grind

theorem independence (a b : Prop) (x : transfer «rabbi-shimon-b-lakish» a b) (h : b) : transfer «rabbi-shimon-b-lakish» (a ∧ True) b ∧ ¬transfer «rabbi-shimon-b-lakish» (a ∧ False) b := by
  unfold transfer at *
  grind

end Talmud.EligibleAnalogy
