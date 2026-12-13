import VerifiedTalmud.Catalog

namespace Talmud.RoyalAgeGap
open Catalog
set_option autoImplicit false

def age (p : Person) (a b : Nat) := (p=«jehoahaz-of-judah» ∧ b=a+2) ∨ (p=«jehoiakim» ∧ a=b+2)

theorem identity (a b : Nat) (x : age «jehoahaz-of-judah» a b) : age «jehoiakim» b a ∧ ¬age «jehoiakim» a b := by
  have distinct : «jehoahaz-of-judah» ≠ «jehoiakim» := by decide
  unfold age at *
  grind

theorem threshold (a b t : Nat) (x : age «jehoiakim» a b) : (b<t ∧ t≤a) ↔ t=b+1 ∨ t=b+2 := by
  have distinct : «jehoahaz-of-judah» ≠ «jehoiakim» := by decide
  unfold age at *
  grind

end Talmud.RoyalAgeGap
