import VerifiedTalmud.Catalog

namespace Talmud.DivorcedRecipient
open Catalog
set_option autoImplicit false

def award (p : Person) (t f d : Nat) := f=0 ∧ (p=«rabbi-akiva» ∧ d=t ∨ p=«rabbi-yose-hagelili» ∧ d=0)

theorem father (t f d : Nat) (x : award «rabbi-akiva» t f d) : award «rabbi-yose-hagelili» t f f ∧ d+f=t := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yose-hagelili» := by decide
  unfold award at *
  grind

theorem coincide (t f d : Nat) (x : award «rabbi-yose-hagelili» t f d) : award «rabbi-akiva» t f d ↔ t=0 := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yose-hagelili» := by decide
  unfold award at *
  grind

end Talmud.DivorcedRecipient
