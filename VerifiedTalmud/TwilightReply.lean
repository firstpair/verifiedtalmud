import VerifiedTalmud.Catalog

namespace Talmud.TwilightReply
open Catalog
set_option autoImplicit false

def answers (p : Person) (t o : Nat) := p=«rabbi-akiva» ∧ (t=1 ∧ (t+o=2 ∨ t+o=3))

theorem omitted (t o : Nat) (x : answers «rabbi-akiva» t o) : 0<o ∧ o≤2 ∧ t≤o := by
  unfold answers at *
  grind

theorem inference (t o : Nat) (x : answers «rabbi-akiva» t o) : (o>t ↔ t+o=3) ∧ (o=t ↔ t+o=2) := by
  unfold answers at *
  grind

end Talmud.TwilightReply
