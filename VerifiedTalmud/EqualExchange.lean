import VerifiedTalmud.Catalog

namespace Talmud.EqualExchange
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 11:2:3.
MODELING: Formalize the elimination of unequal exchanges in the clarification transmitted by Zeira. Treat the numerical examples as representative of the two directions of inequality, with no claim about other elements of liability. -/

def survives (p : Person) (paid : Nat) (received : Nat) := p=«rav-zera» ∧ ¬(paid>received) ∧ ¬(paid<received)

theorem remainingCase (paid : Nat) (received : Nat) : survives «rav-zera» paid received ↔ paid=received := by
  unfold survives at *
  grind

theorem perturbingTheExample (paid : Nat) (received a b : Nat) : survives «rav-zera» paid received → (survives «rav-zera» (paid+a) (received+b) ↔ a=b) := by
  unfold survives at *
  grind

end Talmud.EqualExchange
