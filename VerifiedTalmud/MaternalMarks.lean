import VerifiedTalmud.Catalog

namespace Talmud.MaternalMarks
open Catalog
set_option autoImplicit false

def firstborn (p : Person) (h : Prop) (a b : Nat) := p=«shimon-bar-yochai» ∧ (h ∧ b<a)

theorem gap (h : Prop) (a b : Nat) (k : h) : ¬firstborn «shimon-bar-yochai» h a b ↔ a≤b := by
  unfold firstborn at *
  grind

theorem sign (h : Prop) (a b : Nat) (x : firstborn «shimon-bar-yochai» h a b) : a>0 ∧ ¬firstborn «shimon-bar-yochai» (¬h) a b := by
  unfold firstborn at *
  grind

end Talmud.MaternalMarks
