import VerifiedTalmud.Catalog

namespace Talmud.LayLeader
open Catalog
set_option autoImplicit false

def escort (authority : Person) (i a p : Prop) := authority=«rabbi-yose-b-chalafta» ∧ ((i → ¬p) ∧ (a → i))

theorem exception (i a p : Prop) (x : escort «rabbi-yose-b-chalafta» i a p) (q : a) : i ∧ ¬p := by
  unfold escort at *
  grind

theorem limit (i p : Prop) : (escort «rabbi-yose-b-chalafta» i False p ∨ escort «rabbi-yose-b-chalafta» i True p) ↔ ¬(i ∧ p) := by
  unfold escort at *
  grind

end Talmud.LayLeader
