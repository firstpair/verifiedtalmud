import VerifiedTalmud.Catalog

namespace Talmud.ProfitRisk
open Catalog

/- SOURCE: Bava Metzia 68a:7–8.
MODELING: Ashi questions recording projected profit as principal where heirs may rely on the face amount. Compare documented with realized amounts, assuming no independent adjustment. -/

def overstates (p : Person) (base : Nat) (expected : Nat) (actual : Nat) := p=«rav-ashi» ∧ (base+actual<base+expected)

theorem criterion (base : Nat) (expected : Nat) (actual : Nat) : overstates «rav-ashi» base expected actual ↔ actual<expected := by
  unfold overstates at *
  grind

theorem consequence (base : Nat) (expected : Nat) (actual : Nat) (h : overstates «rav-ashi» base expected actual) : base+expected-(expected-actual)=base+actual := by
  unfold overstates at *
  grind

end Talmud.ProfitRisk
