import VerifiedTalmud.Catalog

namespace Talmud.TreesLaterLand
open Catalog
set_option autoImplicit false

def challenge (p : Person) (t l j s : Prop) := p=«shimon-bar-yochai» ∧ ((t ∧ l → j) ∧ (s → ¬j))

theorem tension (t l j s : Prop) (a : challenge «shimon-bar-yochai» t l j s) (x : t) (y : s) : ¬l ∧ ¬j := by
  unfold challenge at *
  grind

theorem distinguish : challenge «shimon-bar-yochai» True False False True ∧ ¬challenge «shimon-bar-yochai» True True False True := by
  unfold challenge at *
  grind

end Talmud.TreesLaterLand
