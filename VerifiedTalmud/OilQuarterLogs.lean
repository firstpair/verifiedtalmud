import VerifiedTalmud.Catalog

namespace Talmud.OilQuarterLogs
open Catalog

/- SOURCE: Menachot 89a:7.
MODELING: Use Eleazar ben Azaryah’s received amounts. Measure oil in quarter logs for independent offerings. -/

def measure (p : Person) (thanks : Nat) (nazir : Nat) (oil : Nat) := p=«rabbi-elazar-b-azaryah» ∧ oil=2*thanks+nazir

theorem tradeoff (thanks : Nat) (nazir : Nat) (oil : Nat) : measure «rabbi-elazar-b-azaryah» thanks nazir oil → measure «rabbi-elazar-b-azaryah» (thanks+1) nazir (oil+2) ∧ measure «rabbi-elazar-b-azaryah» thanks (nazir+2) (oil+2) := by
  unfold measure at *
  grind

theorem uniqueMix (thanks : Nat) (nazir oil a b : Nat) : measure «rabbi-elazar-b-azaryah» thanks nazir oil → measure «rabbi-elazar-b-azaryah» a b oil → a+b=thanks+nazir → a=thanks ∧ b=nazir := by
  unfold measure at *
  grind

end Talmud.OilQuarterLogs
