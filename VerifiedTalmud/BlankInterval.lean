import VerifiedTalmud.Catalog

namespace Talmud.BlankInterval
open Catalog
set_option autoImplicit false

def reaches (p : Person) (line space gap : Nat) :=
  (p = «ulla» ∧ 2*line+3*space ≤ gap) ∨
  (p = «rabbi-abahu» ∧ line+2*space ≤ gap)

theorem gap (l s g : Nat) :
    reaches «rabbi-abahu» l s g ∧ ¬reaches «ulla» l s g ↔
    l+2*s ≤ g ∧ g < 2*l+3*s := by
  have distinct : «ulla» ≠ «rabbi-abahu» := by decide
  unfold reaches at *
  grind

theorem margin (l s : Nat) :
    reaches «ulla» l s (2*l+4*s) ∧ reaches «rabbi-abahu» l s (2*l+3*s) := by
  have distinct : «ulla» ≠ «rabbi-abahu» := by decide
  unfold reaches at *
  grind

end Talmud.BlankInterval
