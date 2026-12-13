import VerifiedTalmud.Catalog

namespace Talmud.TekoaRoute
open Catalog
set_option autoImplicit false

def linked (p : Person) (r c : Prop) := p=«shimon-bar-yochai» ∨ (r ↔ c)

theorem cross (a b : Prop) : (linked «shimon-bar-yochai» a b ∧ ¬(a ↔ b)) ↔ (a ∧ ¬b ∨ b ∧ ¬a) := by
  unfold linked at *
  grind

theorem route (a b c : Prop) (x : ¬(a ↔ c)) : (linked «shimon-bar-yochai» a b ∧ linked «shimon-bar-yochai» b c) ∧ ((a ↔ b) ↔ ¬(b ↔ c)) := by
  unfold linked at *
  grind

end Talmud.TekoaRoute
