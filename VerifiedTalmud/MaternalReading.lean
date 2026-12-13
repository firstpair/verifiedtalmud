import VerifiedTalmud.Catalog

namespace Talmud.MaternalReading
open Catalog
set_option autoImplicit false

def descent (p : Person) (m c : Prop) := p=«shimon-bar-yochai» ∧ ((m → c) ∧ (¬m → ¬c))

theorem case (m c : Prop) (x : descent «shimon-bar-yochai» m c) : (c → m) ∧ (¬c → ¬m) := by
  unfold descent at *
  grind

theorem contrast (m c : Prop) (x : descent «shimon-bar-yochai» m c) : ¬descent «shimon-bar-yochai» (¬m) c ∧ descent «shimon-bar-yochai» (¬m) (¬c) := by
  unfold descent at x ⊢
  by_cases a : m <;> grind

end Talmud.MaternalReading
