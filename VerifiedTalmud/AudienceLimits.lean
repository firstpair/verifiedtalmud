import VerifiedTalmud.Catalog

namespace Talmud.AudienceLimits
open Catalog
set_option autoImplicit false

def barred (p : Person) (c : Prop) (n : Nat) := p=«rabbi-akiva» ∧ ((c ∧ 2≤n) ∨ (¬c ∧ 3≤n))

theorem separate (n : Nat) : (barred «rabbi-akiva» True n ∧ ¬ barred «rabbi-akiva» False n) ↔ n=2 := by
  unfold barred at *
  grind

theorem last (c : Prop) (n : Nat) : (¬ barred «rabbi-akiva» c n ∧ barred «rabbi-akiva» c (n+1)) ↔ (c ∧ n=1) ∨ (¬c ∧ n=2) := by
  unfold barred at *
  grind

end Talmud.AudienceLimits
