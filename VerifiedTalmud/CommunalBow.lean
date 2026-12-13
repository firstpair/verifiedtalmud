import VerifiedTalmud.Catalog

namespace Talmud.CommunalBow
open Catalog
set_option autoImplicit false

def prayers (p : Person) (b c : Prop) (n : Nat) := p=«bar-kappara» ∧ (n≤3 ∧ (c ↔ b ∧ n=3))

theorem distinguish (b c : Prop) (n : Nat) (x : prayers «bar-kappara» b c n) (h : b) : (c ↔ n=3) ∧ (n=0 → ¬c) := by
  unfold prayers at *
  grind

theorem choice (n : Nat) : (prayers «bar-kappara» True True (n+1) ↔ n=2) ∧ (n=1 → ¬prayers «bar-kappara» True True n) := by
  unfold prayers at *
  grind

end Talmud.CommunalBow
