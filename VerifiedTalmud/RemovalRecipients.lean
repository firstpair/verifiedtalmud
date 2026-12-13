import VerifiedTalmud.Catalog

namespace Talmud.RemovalRecipients
open Catalog
set_option autoImplicit false

def give (p : Person) (t b : Prop) := p=«shimon-bar-yochai» ∧ (t ∨ b)

theorem contrast (t b : Prop) : (give «shimon-bar-yochai» t b ∧ ¬t) ↔ b ∧ ¬t := by
  unfold give at *
  grind

theorem merge (t b : Prop) (x : give «shimon-bar-yochai» t b) : give «shimon-bar-yochai» b t ∧ (¬give «shimon-bar-yochai» t False ↔ ¬t) := by
  unfold give at *
  grind

end Talmud.RemovalRecipients
