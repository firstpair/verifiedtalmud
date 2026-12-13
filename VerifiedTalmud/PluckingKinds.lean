import VerifiedTalmud.Catalog

namespace Talmud.PluckingKinds
open Catalog
set_option autoImplicit false

def classification (p : Person) (n s : Prop) := p=«rav» ∧ ¬n ∧ ¬s ∨ p=«rabbi-shimon-b-lakish» ∧ n ∧ s

theorem distinguish (n s : Prop) (x : classification «rav» n s ∨ classification «rabbi-shimon-b-lakish» n s) : (n ↔ s) ∧ (s ↔ classification «rabbi-shimon-b-lakish» n s) := by
  have distinct : «rav» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold classification at *
  grind

theorem compatible (n s : Prop) (x : classification «rav» n s) : classification «rabbi-shimon-b-lakish» (¬n) (¬s) ∧ ¬classification «rabbi-shimon-b-lakish» n s := by
  have distinct : «rav» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold classification at *
  grind

end Talmud.PluckingKinds
