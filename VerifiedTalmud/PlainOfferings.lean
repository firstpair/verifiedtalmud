import VerifiedTalmud.Catalog

namespace Talmud.PlainOfferings
open Catalog
set_option autoImplicit false

def weigh (p : Person) (a b : Prop) := p=«shimon-bar-yochai» ∧ (a ∧ ¬b)

theorem conflict (a b : Prop) (h : a) : ¬ weigh «shimon-bar-yochai» a b ↔ b := by
  unfold weigh at *
  grind

theorem shared (b c : Prop) : (¬ weigh «shimon-bar-yochai» True b ∧ ¬ weigh «shimon-bar-yochai» True c) ↔ b ∧ c := by
  unfold weigh at *
  grind

end Talmud.PlainOfferings
