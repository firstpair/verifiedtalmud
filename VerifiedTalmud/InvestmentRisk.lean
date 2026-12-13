import VerifiedTalmud.Catalog

namespace Talmud.InvestmentRisk
open Catalog
set_option autoImplicit false

def liquid (p : Person) (f i n : Nat) := p=«rabbi-akiva» ∧ i+n≤f

theorem deficit (f i n : Nat) (h : i≤f) : ¬liquid «rabbi-akiva» f i n ↔ f-i<n := by
  unfold liquid at *
  grind

theorem all (f i : Nat) : liquid «rabbi-akiva» f i f ↔ i=0 := by
  unfold liquid at *
  grind

end Talmud.InvestmentRisk
