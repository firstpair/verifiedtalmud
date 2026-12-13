import VerifiedTalmud.Catalog

namespace Talmud.DefaultDespiteException
open Catalog

/- SOURCE: Chullin 51a:9.
MODELING: Treat Yeimar's preferred presumption as a default for the more frequent of two mutually exclusive explanations. Assume the inspected exceptional case is included in the rare group. -/

def defaultRule (p : Person) (commonCases : Nat) (rareCases : Nat) (errors : Nat) := p=«rav-yeimar» ∧ rareCases<commonCases ∧ 1≤rareCases ∧ errors=rareCases

theorem fallibleMajority (commonCases : Nat) (rareCases : Nat) (errors : Nat) : defaultRule «rav-yeimar» commonCases rareCases errors → 0<errors ∧ 2*errors<commonCases+rareCases := by
  unfold defaultRule at *
  grind

theorem reversedPresumption (commonCases : Nat) (rareCases : Nat) (errors : Nat) : defaultRule «rav-yeimar» commonCases rareCases errors → errors+(commonCases-rareCases)=commonCases ∧ errors<commonCases := by
  unfold defaultRule at *
  grind

end Talmud.DefaultDespiteException
