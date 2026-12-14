import VerifiedTalmud.Catalog

namespace Talmud.CountedLoafException
open Catalog
set_option autoImplicit false

def survives (p : Person) (s l : Prop) (n : Nat) := p=«rabbi-akiva» ∧ (s ∨ l ∨ n<200)

theorem division (s l : Prop) (n : Nat) (h : ¬s) : (survives «rabbi-akiva» s l n ∧ ¬survives «rabbi-akiva» s False n ↔ l ∧ 200≤n) := by
  unfold survives at *
  grind

theorem threshold (s l : Prop) (n : Nat) : (survives «rabbi-akiva» s l n ∧ ¬survives «rabbi-akiva» s l (n+1) ↔ ¬s ∧ ¬l ∧ n=199) := by
  unfold survives at *
  grind

end Talmud.CountedLoafException
