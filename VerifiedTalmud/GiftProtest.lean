import VerifiedTalmud.Catalog

namespace Talmud.GiftProtest
open Catalog
set_option autoImplicit false

def testimony (p : Person) (a b v : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (v ↔ a ∧ b) ∨ p=«rabbi-shimon-b-lakish» ∧ (v ↔ a)

theorem split (a b v w : Prop) (x : testimony «rabbi-yochanan-b-napacha» a b v) (y : testimony «rabbi-shimon-b-lakish» a b w) : (w ∧ ¬v ↔ a ∧ ¬b) ∧ (v → w) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold testimony at *
  grind

theorem survival (a b v : Prop) (x : testimony «rabbi-yochanan-b-napacha» a b v) : (testimony «rabbi-shimon-b-lakish» a b v ↔ (a → b)) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold testimony at *
  grind

end Talmud.GiftProtest
