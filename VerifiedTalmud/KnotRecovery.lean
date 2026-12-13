import VerifiedTalmud.Catalog

namespace Talmud.KnotRecovery
open Catalog
set_option autoImplicit false

def unresolved (p : Person) (s k : Prop) := p=«rav» ∧ (s ∧ ¬k)

theorem twoEvents (a b r : Prop) (x : unresolved «rav» a r) (y : unresolved «rav» b r) : unresolved «rav» (a ∨ b) r ∧ ¬ unresolved «rav» (a ∧ b) True ∧ ¬r := by
  unfold unresolved at *
  grind

theorem independence (a b k : Prop) : (unresolved «rav» a k ∧ ¬ unresolved «rav» b k) ↔ a ∧ ¬b ∧ ¬k := by
  unfold unresolved at *
  grind

end Talmud.KnotRecovery
